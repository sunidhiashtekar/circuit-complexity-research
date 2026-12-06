"""Count distinct relabelings using minimal true input sets of the monotone seeds."""
from itertools import permutations

ORIGINAL_LARGER = 340282366524794019410669833180961308672
ORIGINAL_SMALLER = 340282345449158624273535936788059652096
OPTIONAL_TERMS = ((2, 4, 5), (3, 6), (1, 4, 6), (0, 5, 6))


def conjunction(positions):
    required = sum(1 << i for i in positions)
    return sum(1 << x for x in range(128) if x & required == required)


def family(mask):
    truth_table = ORIGINAL_SMALLER
    for i, term in enumerate(OPTIONAL_TERMS):
        if mask & (1 << i):
            truth_table |= conjunction(term)
    return truth_table


def minimal_terms(table):
    terms = []
    for x in range(128):
        if table & (1 << x):
            bits = tuple(i for i in range(7) if x & (1 << i))
            if all(not table & (1 << (x ^ (1 << i))) for i in bits):
                terms.append(bits)
    rebuilt = 0
    for term in terms:
        rebuilt |= conjunction(term)
    assert rebuilt == table, "minimal terms must reconstruct the whole monotone table"
    return terms


def permutation_orbit(table):
    terms = minimal_terms(table)
    return {
        tuple(sorted(sum(1 << p[i] for i in term) for term in terms))
        for p in permutations(range(7))
    }


def dual(table):
    return sum(1 << x for x in range(128) if not (table >> (127 - x)) & 1)


def seed_orbits():
    guarded = family(0) | conjunction((0, 3, 6))
    seeds = [("guarded", guarded, 11)]
    seeds += [(f"F({m})", family(m), cost)
              for m, cost in [(0, 11), (15, 11), (1, 12), (2, 8), (3, 8), (4, 12), (5, 11),
                              (6, 10), (7, 10), (8, 11), (9, 11), (12, 11), (14, 11), (13, 11)]]
    seen = set()
    for name, table, cost in seeds:
        for label, t in ((name, table), ("dual " + name, dual(table))):
            orbit = permutation_orbit(t)
            assert seen.isdisjoint(orbit), label
            seen.update(orbit)
            yield label, t, cost, orbit


if __name__ == "__main__":
    from collections import Counter
    assert family(15) == ORIGINAL_LARGER
    assert len({family(i) for i in range(16)}) == 16
    assert (family(0) | conjunction((0, 3, 6))) not in {family(i) for i in range(16)}
    counts = Counter()
    for label, t, cost, orbit in seed_orbits():
        print(f"{label:12} {t.bit_count():2} true inputs  {len(orbit):4} relabelings  size {cost}")
        counts[cost] += len(orbit)
    print("Distinct labeled functions by size", dict(sorted(counts.items())))
