# Circuit complexity research

This index links the manuscript, Lean proofs, experiments, and upstream contributions. It records the scope of each result so it can be reproduced or challenged.

| Work | Evidence |
| --- | --- |
| Seven-input Boolean interval | [Manuscript draft](interval/interval.pdf), [LaTeX](interval/interval.tex), and [reproduction instructions](interval/README.md). The theorem gives a sharp eight-binary-gate lower bound over all 524,288 completions. The 16 distinguished functions also have exact physical sizes. |
| Transfer to unrelated families | [Research report](transfer/report.md), [reproduction instructions](transfer/README.md), and [certificate generator](transfer/certificates.py). The examples are threshold functions, parity functions, and graph edge predicates. |
| Original upstream endpoints | [PR #121145](https://github.com/open-goat/pequalnp-proofs/pull/121145) and [PR #120215](https://github.com/open-goat/pequalnp-proofs/pull/120215). Both are prior-cycle submissions and carry project credit. |

## Weekly review

**Week 1, December 6, 2026.** Started from the interval proof and built a focused replay. The first draft relates the result to QBF-based care-set synthesis and SAT-based circuit improvement. Screened two cases in each of three unrelated families under a fixed search budget. The first attempted proof layout paired too few false and true rows, which made the five-cycle generated frontier exceed its state cap. Pairing every selected false row with every selected true row reduced the proof to six small layers. The pairing change preserves the statement because repeated rows add no constraints.

The 12-PR and 6-merge targets start at zero for this cycle. The preceding cycle ended at 75 authored PRs, 37 GitHub merges, and 63 steps credited by the project. The initial desk check for this cycle returned zero offerable assignments. Research time this week has gone toward the preprint and three-family transfer study. The upstream work was limited to screening availability and checking source provenance.

Lean completed the three transfer lower-bound checks. A finite full-layer search found sample minima for 2-of-4 threshold, three-input parity, and the four-cycle at their tested gate budgets. The transfer report documents the checked bounds and the greedy deletion counterexample. A later desk read showed assignment issuance paused.

The five-cycle study then found a ten-set disagreement packing. The exact row-count theorem certifies that every sample with at most nine rows admits a small circuit and that the ten-row sample excludes every circuit at the lower gate budget. The witnesses are rotations of two simple edge modifications. The next comparison is to test the same packing strategy on other graph families and smaller partial tables.

The threshold follow-up identifies all successful samples rather than only their minimum size. The 2-of-4 threshold certificate must contain every weight-one and weight-two row. Each omission has a five-gate witness. [Lean characterization](transfer/ThresholdBoundary.lean)

The next transfer checks establish exact cost four for every six-row sample of three-input parity and a reusable lemma that raises a positive lower bound by adding one row. Applied to a complete bipartite graph, the lemma gives a seven-row specification that forces six gates, with explicit smaller circuits after each possible row deletion. [Parity proof](transfer/ParitySixRows.lean) · [Lifting lemma](transfer/PartialExtension.lean) · [Bipartite proof](transfer/BipartiteRows.lean)

Lean replayed the interval count and the eight-gate construction. Two independent searches found that 13 common rows suffice for the eight-gate lower bound. The kernel replay uses the manuscript's 48-row selection. [Count and construction](interval/count-and-upper.log) · [13-row experiment](interval/compact-sample.json)
