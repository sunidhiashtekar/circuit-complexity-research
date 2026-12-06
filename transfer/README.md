# Partial truth-table certificates outside the original family

[Research report](report.md)

We asked how many rows can be left unspecified while preserving a lower bound on binary gates with free complements. The three families were chosen before the run. A symmetric threshold function counts selected inputs, an affine parity function tests the sum modulo two, and a graph edge predicate tests whether selected vertices contain both ends of an edge.

## First experiment

For each complete table, find the largest excluded gate budget through eight. Fix that budget, then attempt to delete one row at a time in a reproducible shuffled order. Keep a deletion when the smaller table still produces an exhaustive exclusion. A run reaching the state cap contributes no exclusion. In a final pass, check each possible deletion from the retained specification again. The search found a completion with a circuit at the tested gate budget after any single-row deletion from each listed sample. The retained row sets can depend on the deletion order.

| Family and instance | Original rows | Retained rows | Gates excluded |
| --- | ---: | ---: | ---: |
| Threshold 2 of 4 | 16 | 10 | 6 |
| Threshold 3 of 5 | 32 | 17 | 8 |
| Parity on 3 inputs | 8 | 7 | 5 |
| Parity on 4 inputs | 16 | 12 | 8 |
| Four-cycle edge predicate | 16 | 4 | 2 |
| Five-cycle edge predicate | 32 | 10 | 6 |

These are exhaustive native search results for the model and budgets stated above. The table records the best exclusion tested in this experiment. The budget cap cuts off both the threshold 3-of-5 and four-input parity rows. The experiment has no global minimum-row claims. See [the raw record](scout.jsonl) for the selected positive and negative rows and the state and visit counts.

An alternate deletion order retained the same row counts in four of the six cases. Four-input parity used 11 rows in the alternate run and the four-cycle used five. The 2-of-4 threshold and five-cycle retained exactly the same row sets across the two runs. These comparisons describe the tested orders. [Alternate run](scout-seed749.jsonl)

## Formalization

The certificate generator takes one instance per family. It fixes the extra inputs to zero on sampled rows so the existing seven-input Lean framework can certify a statement about **every seven-input completion** with the stated sample. For five-cycle and 2-of-4 threshold, the seven-input incomplete specifications fix ten rows each. Repeating rows only formats the specification for the checker. The generator pairs every selected false row with every selected true row for these three instances. Thus a stock unable to distinguish any cross-label pair is excluded early.

Lean checked the lower bounds `ThresholdFour.cost`, `ParityThree.cost`, and `CycleFive.cost` and the three explicit upper witnesses. The threshold and five-cycle have seven-gate completions. Parity has a witness with six binary gates and two NOTs. [Lower-bound axiom reports](verified.txt) · [Explicit constructions](TransferCircuits.lean) · [Combined sharpness axiom reports](attainment.log)

The additional [minimum-row enumerator](minimum_rows.py) tested a full cardinality layer each for 2-of-4 threshold, parity on three inputs, and the four-cycle. It treats constant samples separately and records any unresolved searches. The observed minima are 10, 7, and 4, respectively, at the tested binary-gate budgets of 6, 5, and 2. [Enumeration results](minimum-rows.jsonl)

A separate encoding asks CaDiCaL for an AND-inverter graph on the sampled rows. It allows unused gates and both signs of every operand and output. It agreed with the exclusions for 2-of-4 threshold, three-input parity, and both cycles, and found a solution one gate above each. It found solutions at nine for 3-of-5 threshold and four-input parity, with both eight-gate exclusion queries timing out. The SAT results are an independent computational check. [Encoding](sat_crosscheck.py) · [Results](sat-crosscheck.jsonl)

The 2-of-4 threshold characterization strengthens its sample minimum to uniqueness. The four weight-one rows and six weight-two rows occur in every certificate at budget six. For each of those rows, a five-gate AND/OR circuit changes only its label. [Threshold characterization](ThresholdBoundary.lean) · [Axiom report](threshold-boundary.log)

For any three distinct rows there is a completion with at most one binary gate and free complements. The minority label can be separated from each majority row by one literal. [Lean statement](ThreeRows.lean) · [Axiom report](three-rows.log)

For the two four-cycle samples, a direct enumeration in Lean independently verifies both two-gate exclusions and each deletion witness. It includes both signs of all input and gate wires, unused gates, and constant columns. [Four-cycle enumeration](CycleFourGreedy.lean) · [Axiom reports](four-cycle.log)

The five-cycle needs exactly ten rows to force a seven-binary-gate lower bound. The proof exhibits ten pairwise disjoint disagreement sets among two sets of five rotated circuits. Any nine-row sample misses one set and therefore has a completion using at most six AND/OR gates. The discovery search and the formal proof are separate. [Exact Lean theorem](CyclePacking.lean) · [Circuits and row sets](CyclePackingData.lean) · [Discovery trace](cycle-five-hitting-trace.jsonl)

`PartialExtension.adds_row` lifts a positive lower bound by forcing the use of an extra pin. The seven-row sample for \(K_{3,4}\) attains the resulting six-gate bound. Each row is necessary within that sample, as the seven deletion witnesses show. [Lifting theorem](PartialExtension.lean) · [Bipartite proof and circuits](BipartiteRows.lean) · [Axiom reports](bipartite.log)

Three-input parity has exact cost four on any six of its eight rows. The lower bound enumerates signed three-gate programs and proves that the enumeration is sound for AND/OR circuits with shared intermediate wires. The upper witness test checks three four-gate expressions under input permutations and sign changes. [Lean proof and formulas](ParitySixRows.lean) · [Axiom reports](parity-six-verified.log)

## Replay

From the maths workspace:

```sh
c++ -O3 -std=c++17 pnp-work/family/full_table_search.cpp -o /tmp/circuit-transfer
python3 research/circuit-complexity/transfer/scout.py /tmp/circuit-transfer > /tmp/scout.jsonl
python3 research/circuit-complexity/transfer/minimum_rows.py /tmp/circuit-transfer /tmp/scout.jsonl
python3 research/circuit-complexity/transfer/sat_crosscheck.py /path/to/cadical /tmp/scout.jsonl
python3 research/circuit-complexity/transfer/cycle_hitting.py /path/to/cadical /tmp/cycle-five-trace.jsonl
python3 research/circuit-complexity/transfer/cycle_packing.py /tmp/cycle-five-trace.jsonl /tmp/CyclePackingDataCandidate.lean
python3 research/circuit-complexity/transfer/certificates.py pnp-work/family /tmp/scout.jsonl /tmp/transfer-proofs
python3 research/circuit-complexity/interval/replay.py pequalnp-proofs/lean --transfer /tmp/transfer-proofs
```

In the standalone artifact, use `family` for `pnp-work/family` and omit `research/circuit-complexity/` from the script paths. Pass `--family family` to `interval/replay.py`. The generic three-row theorem can be replayed on its own with `lake env lean` from the pinned Lean checkout.
