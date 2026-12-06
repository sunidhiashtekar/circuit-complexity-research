"""Build a layer-by-layer certificate for the monotone frontier search."""
from argparse import ArgumentParser
from functools import lru_cache, reduce
from itertools import combinations
from operator import or_
from pathlib import Path

if __package__:
    from .inspect_family import family
else:
    from inspect_family import family

MASK = (1 << 42) - 1
GOAL = MASK << 6


@lru_cache(None)
def separation(wire):
    negative = wire & 63
    return (wire >> 6) & ~(negative * (MASK // 63)) & MASK


def full_coverage(wires):
    return reduce(or_, (separation(w) for w in wires), 0) == MASK


def frontier_rows(truth):
    support = sum(1 << i for i in range(7) if any(
        ((truth >> x) ^ (truth >> (x ^ (1 << i)))) & 1 for x in range(128)))
    negatives, positives = [], []
    for x in range(128):
        if x & ~support:
            continue
        value = (truth >> x) & 1
        neighbors = [x ^ (1 << i) for i in range(7) if (support >> i) & 1 and (x >> i) & 1 == value]
        if all((truth >> y) & 1 != value for y in neighbors):
            (positives if value else negatives).append(x)
    return negatives, positives


def query_columns(truth, selected=None, extra_negative=(), extra_positive=()):
    negatives, positives = selected if selected is not None else frontier_rows(truth)
    negatives, positives = list(negatives), list(positives)
    if not (1 <= len(negatives) <= 6 and 1 <= len(positives) <= 7):
        raise ValueError('this layout requires at most six negative and seven positive frontier rows')
    negatives += [negatives[-1]] * (6 - len(negatives))
    positives += [positives[-1]] * (7 - len(positives))
    if len(extra_negative) > 16 or len(extra_positive) > 35:
        raise ValueError('additional input rows exceed the available bit positions')
    repeated = [p for p in positives for _ in range(6)]
    # Keep one copy of each positive. Additional distinct inputs strengthen the
    # sampled goal even when only the original comparison pairs are used to prune.
    for index,row in enumerate(extra_positive):
        group, offset = index % 7, 1 + index // 7
        repeated[6 * group + offset] = row
    rows = negatives + repeated + list(extra_negative) + [0] * (16-len(extra_negative))
    if any(not 0 <= row < 128 for row in rows):
        raise ValueError('a sampled input must have seven bits')
    if sum(((truth >> x) & 1) << j for j, x in enumerate(rows)) != GOAL:
        raise ValueError('unexpected sampled target')
    return [sum(((x >> i) & 1) << j for j, x in enumerate(rows)) for i in range(7)]


class FoundCircuit(ValueError):
    def __init__(self, gates):
        super().__init__('target reached in the proposed rejection')
        self.gates = gates


def layers(roots, budget, state_limit=None, trace=False, extra_false=(), layout=(6, 7)):
    negative_count, positive_count = layout
    pairs = negative_count * positive_count
    if min(layout) < 1 or pairs + negative_count > 64:
        raise ValueError('comparison layout exceeds one word')
    mask = (1 << pairs) - 1
    goal = mask << negative_count
    negatives = (1 << negative_count) - 1
    @lru_cache(None)
    def comparisons(w):
        covered = (w >> negative_count) & ~((w & negatives) * (mask // negatives)) & mask
        for j, bit in enumerate(extra_false, 1):
            if not (w >> bit) & 1:
                covered |= ((w >> negative_count) & mask) << (pairs*j)
        return covered
    required = (1 << (pairs*(1+len(extra_false)))) - 1
    parent = {}
    def witness(k, ws, last=None):
        gates = [last] if last is not None else []
        while (k, ws) in parent:
            ws, gate = parent[k, ws]
            gates.append(gate)
            k += 1
        return FoundCircuit(list(reversed(gates)))

    levels = {budget: {ws for n in range(len(roots)+1) for ws in combinations(sorted(roots), n)
                       if n <= budget+1 and reduce(or_, map(comparisons, ws), 0) == required}}
    for k in range(budget, 0, -1):
        next_level = set()
        for ws in levels[k]:
            if goal in ws:
                raise witness(k, ws)
            for a, b in combinations(ws, 2):
                rest = tuple(w for w in ws if w not in (a, b))
                other = reduce(or_, map(comparisons, rest), 0)
                for op, z in ((0, a & b), (1, a | b)):
                    if z in ws:
                        continue
                    covered = other | comparisons(z)
                    for keep, extra in (((),0), ((a,),comparisons(a)), ((b,),comparisons(b)),
                                        ((a,b),comparisons(a)|comparisons(b))):
                        if len(rest)+len(keep)+1 <= k and (covered | extra) == required:
                            child = tuple(sorted((z, *rest, *keep)))
                            if goal in child:
                                raise witness(k, ws, (op, a, b, z))
                            if trace and child not in next_level:
                                parent[k-1, child] = ws, (op, a, b, z)
                            next_level.add(child)
                            if state_limit and len(next_level) > state_limit:
                                raise OverflowError('layer exceeded the scouting limit')
        levels[k-1] = next_level
    if any(goal in ws for ws in levels[0]):
        raise ValueError('target reached at the last gate')
    return levels


def hash_state(ws):
    return sum((x % 65521)**2 for x in ws)


def generate(mask, budget, directory, bucket_target, selected=None, *, custom=None):
    # A separate caller may assemble the final theorem for a different truth table.
    table = family(mask) if custom is None else custom['table']
    prefix = f'Mask{mask}' if custom is None else custom['prefix']
    if selected is None:
        selected = {
            12: ((47, 55, 79, 89, 98, 104), (56, 82, 84, 97, 100, 106, 112)),
            13: ((31, 47, 51, 79, 89, 98), (52, 56, 82, 84, 97, 100, 112)),
            14: ((31, 47, 55, 71, 81, 98), (56, 72, 82, 84, 97, 100, 112)),
        }.get(mask)
    additional = ()
    extra_positive = ()
    if custom is not None:
        selected = custom['negative'], custom['positive']
        additional = custom.get('extra_negative', ())
        extra_positive = custom.get('extra_positive', ())
    if selected is None:
        negatives, positives = frontier_rows(table)
        selected = (negatives[:6], positives)
        additional = negatives[6:]
    guard_bits = tuple(range(48,48+len(additional)))
    columns = query_columns(table, selected, additional, extra_positive)
    roots = sorted(set(columns) - {0, (1 << 64)-1})
    levels = layers(roots,budget,extra_false=guard_bits)
    previous = None
    output = []
    for k in range(1,budget+1):
        group = f'{prefix}K{k}'
        states = sorted(levels[k])
        count = max(1, (len(states)+bucket_target-1)//bucket_target)
        buckets = [[] for _ in range(count)]
        for state in states:
            buckets[hash_state(state) % count].append(list(state))
        imported = previous or ('ExtraFrontier' if guard_bits else 'FrontierCertificate')
        check_step = 'compactStep' if guard_bits else 'step'
        blocked = previous + '.blocked' if previous else 'start'
        sound = previous + '.sound' if previous else 'start_sound'
        setup = ['open MonotoneReplay.Frontier PEqualNP.Outside.V_meta_113027__k11.CoreSearch',
                 f'namespace {group}', 'set_option maxRecDepth 64000', 'set_option maxHeartbeats 0']
        imports = [f'import {imported}']
        text = []
        # Compiling a few hundred states per process bounds kernel working memory.
        for offset in range(0, count, 12):
            declarations = []
            for i in range(offset, min(count, offset+12)):
                declarations += [f'def b{i} : List (List W) := {buckets[i]}',
                                 f'theorem ok{i} : b{i}.all ({check_step} {k-1} {blocked}) = true := by decide +kernel']
            if count <= 12:
                text = declarations
            else:
                part = f'{group}Part{offset//12}'
                source = [f'import {imported}', *setup, *declarations, f'end {group}']
                (directory/(part+'.lean')).write_text('\n'.join(source)+'\n')
                imports.append('import '+part)
                output.append(part)
        text = [*imports, *setup, *text]
        def dispatch(lo, hi):
            if hi == lo+1:
                return f'⟨b{lo}, ok{lo}⟩'
            mid = (lo+hi)//2
            return f'(if i < {mid} then {dispatch(lo, mid)} else {dispatch(mid, hi)})'
        lookup = f'checkedLookup {count} pick'
        proof = (f'checkedLookup_of_sound (fun _ => compactStep_sound {sound}) {count} pick'
                 if guard_bits else f'checkedLookup_sound {sound} {count} pick')
        for bit in guard_bits:
            lookup = f'withFalseRow {bit} ({lookup})'
            proof = f'withFalseRow_sound {bit} (by decide +kernel) ({proof})'
        text += [f'def pick (i : Nat) : {{b : List (List W) // b.all ({check_step} {k-1} {blocked}) = true}} :=',
                 '  '+dispatch(0, count),
                 f'def blocked := {lookup}',
                 f'theorem sound (ws : List W) : ws.Nodup → blocked ws = true → ¬live MonotoneReplay.ops MonotoneReplay.Frontier.goal {k} ws.toFinset := {proof} ws',
                 f'end {group}']
        (directory/(group+'.lean')).write_text('\n'.join(text)+'\n')
        output.append(group)
        print(group,len(states),count,max(map(len,buckets)),flush=True)
        previous = group
    if custom is not None:
        return columns, roots, previous, output
    final = f'Mask{mask}Proof'
    statement = f"""import {previous}
import ElevenGateFamily

namespace {final}
open PEqualNP.CircuitLowerBounds PEqualNP.MetaComplexity ElevenGateFamily
open PEqualNP.Outside.V_meta_113027__k11.CoreSearch MonotoneReplay.Frontier

set_option maxHeartbeats 0 in
set_option maxRecDepth 64000 in
theorem no_monotone : ¬ ∃ c : Circuit, Monotone2 c ∧ c.size ≤ {budget} ∧
    ∀ x, c.eval (List.ofFn x) = family {mask} x := by
  refine exclude_circuit {columns} {roots} (by decide +kernel) ?_ ?_ {previous}.blocked {previous}.sound ?_
  · unfold MonotoneReplay.available
    decide +kernel
  · unfold PEqualNP.Outside.V_meta_113027__k11.CoreSearch.Rep
    decide +kernel
  · decide +kernel
end {final}
#print axioms {final}.no_monotone
"""
    (directory/(final+'.lean')).write_text(statement)
    output.append(final)
    return columns, roots, previous, output


if __name__ == '__main__':
    cli = ArgumentParser(description=__doc__)
    cli.add_argument('mask', type=int)
    cli.add_argument('budget', type=int)
    cli.add_argument('directory', type=Path)
    cli.add_argument('--bucket-target', type=int, default=24)
    args = cli.parse_args()
    args.directory.mkdir(parents=True, exist_ok=True)
    generate(args.mask, args.budget, args.directory, args.bucket_target)
