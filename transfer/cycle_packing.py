"""Extract a disjoint packing of disagreement sets and emit Lean witnesses."""
from argparse import ArgumentParser
import json
from pathlib import Path

from cycle_hitting import interpret


def permute_word(word, permutation):
    n = len(permutation)
    return sum(1 << sum(((row >> i) & 1) << j for i, j in enumerate(permutation))
               for row in range(1 << n) if word >> row & 1)


def orient(n, gates, output, permutation):
    """Translate a signed append-only program to ordinary gates with explicit NOTs."""
    physical = []
    next_wire = 7   # The Lean family's circuit type is evaluated on seven inputs.
    false_wire = 128
    wires = {1: (false_wire, True)}
    wires.update((i + 2, (permutation[i], False)) for i in range(n))
    negated = {}

    def materialize(encoded, available):
        polarity, slot = divmod(encoded, available)
        wire, inverted = wires[slot + 1]
        if bool(polarity) == inverted:
            return wire
        if wire not in negated:
            negated[wire] = next_wire + len(physical)
            physical.append(('not', [wire]))
        return negated[wire]

    for k, (a, b) in enumerate(gates, n + 1):
        operands = [materialize(a, k), materialize(b, k)]
        wires[k + 1] = (next_wire + len(physical), False)
        physical.append(('and', operands))
    result = materialize(output, n + 1 + len(gates))
    return physical, result


def eval_physical(program, output, row):
    values = [bool(row >> i & 1) for i in range(7)]

    def read(i):
        return values[i] if i < len(values) else False

    for op, ins in program:
        values.append(all(map(read, ins)) if op == 'and' else not read(ins[0]))
    return read(output)


def pack(trace):
    target = sum(1 << row for row in range(32)
                 if any(row >> i & row >> ((i+1) % 5) & 1 for i in range(5)))
    masks = {}
    for line in trace.read_text().splitlines():
        w = json.loads(line)
        assert interpret(5, w['gates'], w['output']) ^ target == w['difference']
        for step in (-1, 1):
            for first in range(5):
                perm = tuple((first + step*i) % 5 for i in range(5))
                difference = permute_word(w['difference'], perm)
                masks.setdefault(difference, (w, perm))
    minimal = []
    for mask in sorted(masks, key=lambda m: (m.bit_count(), m)):
        if not any(mask & found == found for found in minimal):
            minimal.append(mask)
    # The experiment exposes a packing whose size is certified separately in Lean.
    if len(minimal) != 10 or any(a & b for i, a in enumerate(minimal) for b in minimal[:i]):
        raise ValueError('the searched minimal masks do not form the required ten-set packing')
    cases = []
    for mask in minimal:
        w, perm = masks[mask]
        program, output = orient(5, w['gates'], w['output'], perm)
        assert sum(eval_physical(program, output, r) << r for r in range(32)) == target ^ mask
        cases.append((mask, program, output))
    return cases


def lean_source(cases):
    groups = []
    circuits = []
    for mask, gates, output in cases:
        groups.append('{' + ', '.join(str(r) for r in range(32) if mask >> r & 1) + '}')
        gates = ', '.join(f'⟨.{op}, {ins}⟩' for op, ins in gates)
        circuits.append(f'⟨[{gates}], {output}⟩')
    return ('import TransferCircuits\n\nnamespace CyclePackingData\n'
            'open PEqualNP.CircuitLowerBounds\n\n'
            'def groups : Fin 10 → Finset (Fin 32) := ![' + ', '.join(groups) + ']\n\n'
            'def circuits : Fin 10 → Circuit := ![\n  ' + ',\n  '.join(circuits) +
            '\n]\n\nend CyclePackingData\n')


if __name__ == '__main__':
    p = ArgumentParser(description=__doc__)
    p.add_argument('trace', type=Path)
    p.add_argument('output', type=Path)
    args = p.parse_args()
    args.output.write_text(lean_source(pack(args.trace)))
