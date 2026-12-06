"""Find minimum samples by covering disagreements with explicit small circuits."""
from argparse import ArgumentParser
import json
from pathlib import Path
from subprocess import TimeoutExpired
from tempfile import TemporaryDirectory

from sat_crosscheck import CNF, encode, sat_model


def pick(choices, model):
    return next(i for i, word in enumerate(choices) if word in model)


def interpret(n, gates, output):
    mask = (1 << (1 << n)) - 1
    wires = [mask] + [sum(1 << row for row in range(1 << n) if row >> pin & 1)
                      for pin in range(n)]

    def read(index):
        slot, complement = index % len(wires), index >= len(wires)
        return mask ^ wires[slot] if complement else wires[slot]

    for a, b in gates:
        wires.append(read(a) & read(b))
    return read(output)


def hit_model(solver, path, nrows, limit, masks):
    form = CNF()
    chosen = [form.fresh() for _ in range(nrows)]
    for mask in sorted(masks):
        form.clauses.append([v for i, v in enumerate(chosen) if mask >> i & 1])
    if limit < nrows:
        previous = [-1] * (limit + 1)
        for v in chosen:
            current = [form.fresh() for _ in previous]
            form.clauses.append([-v, current[0]])
            for j, prev in enumerate(previous):
                form.clauses.append([-prev, current[j]])
                if j + 1 < len(current):
                    form.clauses.append([-v, -prev, current[j + 1]])
            previous = current
        form.clauses.append([-previous[-1]])
    model = sat_model(form, solver, path)
    if model is None:
        return None
    sample = [i for i, v in enumerate(chosen) if v in model]
    if len(sample) > limit:
        raise ValueError('invalid cardinality encoding')
    # Padding preserves coverage and reduces the number of arbitrary oracle choices.
    sample.extend([i for i in range(nrows) if i not in sample][:limit - len(sample)])
    return sample


def cycle_orbit(mask, n):
    for offset in range(n):
        for direction in (-1, 1):
            images = [sum(((row >> i) & 1) << ((offset + direction*i) % n) for i in range(n))
                      for row in range(1 << n)]
            yield sum(1 << image for row, image in enumerate(images) if mask >> row & 1)


def search(solver, n, budget, limit, iterations, trace):
    target = sum(1 << row for row in range(1 << n)
                 if any(row >> i & row >> ((i+1) % n) & 1 for i in range(n)))
    masks = set()
    with TemporaryDirectory() as temp:
        path = Path(temp) / 'query.cnf'
        for iteration in range(iterations):
            sample = hit_model(solver, path, 1 << n, limit, masks)
            if sample is None:
                return dict(status='no-sample-at-budget', masks=len(masks), iterations=iteration)
            labels = [bool(target >> i & 1) for i in sample]
            form = encode(n, sample, labels, budget)
            try:
                model = sat_model(form, solver, path, timeout=12)
            except TimeoutExpired:
                return dict(status='oracle-time-cap', sample=sample, masks=len(masks), iterations=iteration)
            if model is None:
                return dict(status='sample-found', sample=sample, masks=len(masks), iterations=iteration)
            gates = [(pick(a, model), pick(b, model)) for a, b in form.gate_selectors]
            output = pick(form.output_selectors, model)
            word = interpret(n, gates, output)
            diff = word ^ target
            if not diff or any(diff >> i & 1 for i in sample) or diff in masks:
                raise ValueError('invalid counterexample circuit')
            masks.update(cycle_orbit(diff, n))
            trace.write(json.dumps(dict(sample=sample, gates=gates, output=output, difference=diff)) + '\n')
    return dict(status='iteration-cap', masks=len(masks), iterations=iterations)


if __name__ == '__main__':
    p = ArgumentParser(description=__doc__)
    p.add_argument('solver', type=Path)
    p.add_argument('transcript', type=Path)
    p.add_argument('--vertices', type=int, default=5, choices=(4, 5, 6))
    p.add_argument('--binary-budget', type=int, default=6)
    p.add_argument('--row-limit', type=int, default=9)
    p.add_argument('--iterations', type=int, default=600)
    args = p.parse_args()
    with args.transcript.open('w', buffering=1) as trace:
        outcome = search(args.solver.resolve(), args.vertices, args.binary_budget, args.row_limit,
                         args.iterations, trace)
    print(json.dumps(outcome))
