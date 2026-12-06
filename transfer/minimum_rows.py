"""Check global sample minima for small cases by covering a full cardinality layer."""
from argparse import ArgumentParser
from collections import Counter
from itertools import combinations
import json
from pathlib import Path
import re
import subprocess

from scout import cases, halves


REPLY = re.compile(r'(\d+) status=([012]) states=(\d+) visits=(\d+)')


def check_layer(binary, n, budget, positives, count):
    rows = list(range(1 << n))
    mixed = []
    tallies = Counter()
    for sample in combinations(rows, count):
        s = set(sample)
        p, q = s & positives, s - positives
        if p and q:
            mixed.append((sample, p, q))
        else:
            tallies['constant'] += 1
    request = ''.join(' '.join(map(str, (index, n, budget, *halves(p), *halves(q)))) + '\n'
                      for index, (_, p, q) in enumerate(mixed))
    reply = subprocess.run([binary, '--partial', '100000'], input=request, text=True,
                           capture_output=True, check=True).stdout.splitlines()
    if len(reply) != len(mixed):
        raise ValueError('missing search results')
    blockers = []
    visits = 0
    for index, line in enumerate(reply):
        match = REPLY.fullmatch(line)
        if match is None or int(match[1]) != index:
            raise ValueError(f'invalid search response {line!r}')
        status = ('excluded', 'reachable', 'state-cap')[int(match[2])]
        tallies[status] += 1
        visits += int(match[4])
        if status == 'excluded':
            blockers.append(mixed[index][0])
    return dict(rows=count, counts=dict(tallies), visits=visits), blockers


def check_minimum(binary, n, positive, budget, sample):
    current = tuple(sorted(sample))
    layers = []
    while len(current) > 1:
        res, exclusions = check_layer(binary, n, budget, positive, len(current) - 1)
        layers.append(res)
        if exclusions:
            current = exclusions[0]
        else:
            return dict(sample=current, layers=layers,
                        global_minimum=len(current) if res['counts'].get('state-cap', 0) == 0 else None)
    raise AssertionError('a one-row specification has a constant completion')


if __name__ == '__main__':
    p = ArgumentParser(description=__doc__)
    p.add_argument('binary', type=Path)
    p.add_argument('scout_report', type=Path)
    args = p.parse_args()
    defined = {name: (n, positive) for _, name, n, _, positive in cases()}
    shortlist = {'threshold-2-of-4', 'parity-3', 'cycle-4-edge'}
    for line in args.scout_report.read_text().splitlines():
        case = json.loads(line)
        name = case['name']
        if name not in shortlist:
            continue
        assert case['selected']['status'] == 'excluded'
        budget = case['selected']['budget']
        n, positive = defined[name]
        result = check_minimum(args.binary.resolve(), n, positive, budget,
                               case['positives'] + case['negatives'])
        print(json.dumps(dict(name=name, budget=budget, **result)), flush=True)
