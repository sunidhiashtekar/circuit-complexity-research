"""Find row subsets that retain an observed lower bound in three circuit families."""
import argparse
import json
from pathlib import Path
import random
import re
import subprocess


def cases():
    for count, threshold in [(4, 2), (5, 3)]:
        yield 'threshold', f'threshold-{threshold}-of-{count}', count, 8, {
            row for row in range(1 << count) if row.bit_count() >= threshold
        }
    for count in (3, 4):
        yield 'parity', f'parity-{count}', count, 8, {
            row for row in range(1 << count) if row.bit_count() % 2 == 1
        }
    for count in (4, 5):
        edges = [(i, (i + 1) % count) for i in range(count)]
        yield 'graph-edge', f'cycle-{count}-edge', count, 8, {
            row for row in range(1 << count) if any(row >> i & row >> j & 1 for i, j in edges)
        }


def halves(rows):
    word = sum(1 << row for row in rows)
    return word >> 64, word & ((1 << 64) - 1)


def run(binary, state_cap, name, n, cap, positives, seed):
    negatives = set(range(1 << n)) - positives
    with subprocess.Popen([binary, '--partial', str(state_cap)], text=True,
                          stdin=subprocess.PIPE, stdout=subprocess.PIPE) as process:
        def query(k, pos, neg):
            args = [0, n, k, *halves(pos), *halves(neg)]
            process.stdin.write(' '.join(map(str, args)) + '\n')
            process.stdin.flush()
            line = process.stdout.readline()
            match = re.fullmatch(r'0 status=([012]) states=(\d+) visits=(\d+)\n', line)
            if not match:
                raise RuntimeError(f'{name}: invalid search response {line!r}')
            status, states, visits = map(int, match.groups())
            return dict(budget=k, status=('excluded', 'reachable', 'state-cap')[status],
                        states=states, visits=visits)

        full = []
        for cost in range(n - 2, cap + 1):
            full.append(query(cost, positives, negatives))
            if full[-1]['status'] != 'excluded':
                break
        excluded = [k for k in full if k['status'] == 'excluded']
        if not excluded:
            raise RuntimeError(f'{name}: choose a lower starting budget')
        bound = excluded[-1]['budget']
        rows = sorted(positives | negatives)
        random.Random(seed).shuffle(rows)
        pos, neg = positives.copy(), negatives.copy()
        for row in rows:
            cell = pos if row in pos else neg
            if len(cell) == 1:
                continue
            cell.remove(row)
            if query(bound, pos, neg)['status'] != 'excluded':
                cell.add(row)
        selected = query(bound, pos, neg)
        # A timeout in a deletion trial must never count as evidence of irreducibility.
        deletion_checks = {row: query(bound, pos - {row}, neg - {row})['status']
                           for row in sorted(pos | neg)
                           if min(len(pos - {row}), len(neg - {row})) != 0}
        process.stdin.close()
        if process.wait():
            raise RuntimeError(f'{name}: scout process failed')
    return dict(name=name, inputs=n, full=full, selected=selected, positives=sorted(pos),
                negatives=sorted(neg), deletion_checks=deletion_checks)


if __name__ == '__main__':
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument('binary', type=Path, help='compiled full_table_search.cpp')
    parser.add_argument('--state-cap', type=int, default=100_000)
    parser.add_argument('--seed', type=int, default=14729)
    args = parser.parse_args()
    results = []
    for family, name, n, cap, positive in cases():
        # Check the cheap essential-input bound too, so a read-once control has an exclusion.
        case = run(args.binary.resolve(), args.state_cap, name, n, cap, positive, args.seed)
        case['family'] = family
        results.append(case)
        print(json.dumps(case), flush=True)
