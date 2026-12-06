"""Generate Lean certificates for small partial truth tables from the transfer scout."""
import argparse
from itertools import product
import json
from pathlib import Path
import sys


def lean_list(items):
    return '[' + ', '.join(map(str, items)) + ']'


def columns(case):
    # Cover every false/true pair in the 32 collision tests before padding.
    pairs = list(product(case['negatives'], case['positives']))
    if not 0 < len(pairs) <= 32:
        raise ValueError('the selected case exceeds the 32 comparison slots')
    pairs += [pairs[0]] * (32 - len(pairs))
    points = [pair[polarity] for polarity in (0, 1) for pair in pairs]
    return [sum((point >> pin & 1) << row for row, point in enumerate(points))
            for pin in range(case['inputs'])]


def generate(source, reports, output):
    sys.path.insert(0, str(source))
    from free_certificate import generate as frontier

    output.mkdir(parents=True, exist_ok=True)
    proof_sources = []
    selected = {'threshold-2-of-4': 'ThresholdFour', 'parity-3': 'ParityThree',
                'cycle-4-edge': 'CycleFour', 'cycle-5-edge': 'CycleFive'}
    for line in reports.read_text().splitlines():
        case = json.loads(line)
        if case['name'] not in selected:
            continue
        name = selected[case['name']]
        cols = columns(case)
        budget = case['selected']['budget']
        modules = frontier(name, tuple(cols), budget, output, max_states=70_000)
        proof_sources.extend(modules)
        path = output / f'{name}.lean'
        path.write_text(f"""import BinaryCost
import {modules[-1]}

namespace {name}
open PEqualNP.CircuitLowerBounds PEqualNP.MetaComplexity
open PEqualNP.Outside.V_meta_113027__k11
open CoreSearch

def roots : List W := {lean_list(cols)}
def columns : List W := roots ++ {lean_list([0] * (7 - len(cols)))}
def positives : List Nat := {lean_list(case['positives'])}
def negatives : List Nat := {lean_list(case['negatives'])}

def Fits (f : X → Bool) : Prop := ∀ x, (tableIndex x ∈ positives → f x = true) ∧
  (tableIndex x ∈ negatives → f x = false)

theorem binary_lower {{f : X → Bool}} (fits : Fits f) : Low {budget + 1} f := by
  apply FreeFrontier.lower (n := {budget}) columns roots (by decide +kernel) (by decide +kernel) _
    {modules[-1]}.blocked {modules[-1]}.sound (by decide +kernel)
  intro i
  have covered : ∀ j : Fin 64, tableIndex (point columns j) ∈
      (if columnBit goal j then positives else negatives) := by decide +kernel
  have frow := fits (point columns i)
  have mem := covered i
  cases e : columnBit goal i with
  | false => exact frow.2 (by simpa [e] using mem)
  | true => exact frow.1 (by simpa [e] using mem)

theorem cost {{f : X → Bool}} (fits : Fits f) (c : Circuit) (valid : FanInTwo c)
    (computes : ∀ x, c.eval (List.ofFn x) = f x) :
    {budget + 1} + (c.gates.filter isNot).length ≤ c.size :=
  BinaryCost.cost_with_negations (binary_lower fits) c valid computes

end {name}
#print axioms {name}.binary_lower
#print axioms {name}.cost
""")
        proof_sources.append(name)
    if not {'ThresholdFour', 'ParityThree', 'CycleFive'} <= set(proof_sources):
        raise ValueError('missing a selected case')
    examples_to_copy = ['TransferCircuits', 'TransferExamples', 'ThreeRows', 'CycleFourGreedy',
                        'CyclePackingData', 'CyclePacking', 'ThresholdBoundary', 'PartialExtension',
                        'ParitySixRows']
    if 'CycleFour' in proof_sources:
        examples_to_copy.append('BipartiteRows')
    for name in examples_to_copy:
        examples = Path(__file__).resolve().with_name(name + '.lean')
        (output / examples.name).write_bytes(examples.read_bytes())
        proof_sources.append(name)
    return proof_sources


if __name__ == '__main__':
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument('family_source', type=Path)
    parser.add_argument('scout_report', type=Path)
    parser.add_argument('output', type=Path)
    args = parser.parse_args()
    print('\n'.join(generate(args.family_source, args.scout_report, args.output)))
