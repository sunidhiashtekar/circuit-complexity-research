"""Cross-check the row exclusions with a separate circuit-to-SAT encoding."""
from argparse import ArgumentParser
from itertools import combinations
import json
from pathlib import Path
import subprocess
from tempfile import TemporaryDirectory


class CNF:
    def __init__(self):
        self.variables = 1
        self.clauses = [[1]]  # Variable 1 represents the constant true.

    def fresh(self):
        self.variables += 1
        return self.variables

    def exactly_one(self, count):
        choices = [self.fresh() for _ in range(count)]
        self.clauses.append(choices)
        self.clauses.extend([-a, -b] for a, b in combinations(choices, 2))
        return choices

    def write(self, path):
        header = f'p cnf {self.variables} {len(self.clauses)}\n'
        path.write_text(header + ''.join(' '.join(map(str, c)) + ' 0\n' for c in self.clauses))


def encode(arity, rows, labels, budget):
    cnf = CNF()
    cnf.gate_selectors = []
    wires = [[1] * len(rows)]
    wires.extend([[1 if row >> pin & 1 else -1 for row in rows] for pin in range(arity)])
    for _ in range(budget):
        # The selectors are global, whereas a selected operand has one value per row.
        stock = wires + [[-v for v in wire] for wire in wires]
        left, right = cnf.exactly_one(len(stock)), cnf.exactly_one(len(stock))
        cnf.gate_selectors.append((left, right))
        cnf.clauses.extend([-a, -b] for i, a in enumerate(left) for b in right[:i])
        result = []
        for refs in zip(*stock):
            a, b, out = (cnf.fresh() for _ in range(3))
            for value, selectors in ((a, left), (b, right)):
                for select, ref in zip(selectors, refs):
                    cnf.clauses.extend(([-select, -value, ref], [-select, value, -ref]))
            cnf.clauses.extend(([-out, a], [-out, b], [out, -a, -b]))
            result.append(out)
        wires.append(result)
    outputs = wires + [[-v for v in wire] for wire in wires]
    cnf.output_selectors = cnf.exactly_one(len(outputs))
    for select, col in zip(cnf.output_selectors, outputs):
        cnf.clauses.extend([-select, v if label else -v] for v, label in zip(col, labels))
    return cnf


def sat_model(form, solver, path, timeout=45):
    form.write(path)
    done = subprocess.run([solver, '-q', path], text=True, capture_output=True, timeout=timeout)
    if done.returncode == 20:
        return None
    if done.returncode != 10:
        raise RuntimeError(f'CaDiCaL failed: {done.stdout}\n{done.stderr}')
    model = set(int(v) for line in done.stdout.splitlines() if line.startswith('v ')
                for v in line[2:].split())
    if not all(any(lit in model for lit in clause) for clause in form.clauses):
        raise ValueError('CaDiCaL model fails direct CNF validation')
    return model


def query(solver, path, arity, case, k):
    yes, no = case['positives'], case['negatives']
    form = encode(arity, no + yes, [False] * len(no) + [True] * len(yes), k)
    try:
        model = sat_model(form, solver, path)
    except subprocess.TimeoutExpired:
        return dict(budget=k, status='time-cap', variables=form.variables, clauses=len(form.clauses))
    return dict(budget=k, status='reachable' if model is not None else 'excluded',
                variables=form.variables, clauses=len(form.clauses))


if __name__ == '__main__':
    p = ArgumentParser(description=__doc__)
    p.add_argument('solver', type=Path)
    p.add_argument('scout_report', type=Path)
    p.add_argument('--through', type=int, default=9)
    args = p.parse_args()
    cases = [json.loads(line) for line in args.scout_report.read_text().splitlines()]
    with TemporaryDirectory() as temp:
        form = Path(temp) / 'sample.cnf'
        for case in cases:
            k = case['selected']['budget']
            results = [query(args.solver.resolve(), form, case['inputs'], case, bound)
                       for bound in (k, k + 1) if bound <= args.through]
            if results and results[0]['status'] == 'reachable':
                raise ValueError(f'scout exclusion disagrees with the SAT model: {case["name"]}')
            print(json.dumps(dict(name=case['name'], results=results)), flush=True)
