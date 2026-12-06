"""Check the 13-row interval certificate with two independent native searches."""
from argparse import ArgumentParser
import json
from pathlib import Path
import subprocess
import sys
from tempfile import TemporaryDirectory


HERE = Path(__file__).resolve().parent
POSITIVE = [59, 60, 87, 101, 102, 107, 112]
NEGATIVE = [30, 43, 51, 71, 81, 96]


def verify(binary, solver, family_sources):
    sys.path[:0] = [str(family_sources), str(HERE.parent / 'transfer')]
    from inspect_family import family
    from sat_crosscheck import query
    from scout import halves

    lower, upper = family(0), family(15)
    assert all(lower >> row & 1 for row in POSITIVE)
    assert all(not upper >> row & 1 for row in NEGATIVE)

    case = dict(positives=POSITIVE, negatives=NEGATIVE)
    omissions = [None, *sorted(POSITIVE + NEGATIVE)]
    request = []
    for i, omitted in enumerate(omissions):
        positive = [row for row in POSITIVE if row != omitted]
        negative = [row for row in NEGATIVE if row != omitted]
        request.append(' '.join(map(str, (i, 7, 7, *halves(positive), *halves(negative)))))
    result = subprocess.run([binary, '--partial', '80000'], input='\n'.join(request) + '\n',
                            text=True, capture_output=True, timeout=60, check=True)
    native = []
    for line, omitted in zip(result.stdout.splitlines(), omissions, strict=True):
        index, state, states, visits = line.split()
        if int(index) != len(native):
            raise ValueError(f'unexpected result index in {line!r}')
        status = {'0': 'excluded', '1': 'reachable', '2': 'state-cap'}[state.partition('=')[2]]
        native.append(dict(budget=7, omitted=omitted, status=status,
                           states=int(states.partition('=')[2]), visits=int(visits.partition('=')[2])))
    with TemporaryDirectory() as scratch:
        sat = [query(solver, Path(scratch) / 'sample.cnf', 7, case, budget) for budget in (7, 8)]
    if native[0]['status'] != 'excluded' or any(item['status'] != 'reachable' for item in native[1:]):
        raise ValueError(f'unexpected exhaustive results: {native}')
    if [item['status'] for item in sat] != ['excluded', 'reachable']:
        raise ValueError(f'unexpected SAT results: {sat}')
    return dict(**case, exhaustive=native, sat=sat)


if __name__ == '__main__':
    parser = ArgumentParser(description=__doc__)
    parser.add_argument('binary', type=Path, help='compiled full_table_search.cpp')
    parser.add_argument('solver', type=Path, help='CaDiCaL executable')
    parser.add_argument('--family', type=Path, default=HERE.parents[2] / 'pnp-work' / 'family')
    args = parser.parse_args()
    print(json.dumps(verify(args.binary.resolve(), args.solver.resolve(), args.family.resolve()), indent=2))
