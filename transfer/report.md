# How many truth-table rows force a circuit lower bound?

**Sunidhi Ashtekar · December 2026 · Research report**

A partially specified Boolean table labels a set of input rows and leaves all other outputs free. We ask for the smallest number of labeled rows inherited from a given function that already excludes a circuit budget. We count binary AND/OR gates and give complementation at zero cost. A binary lower bound in this model remains valid for ordinary AND/OR/NOT circuits, including circuits that share intermediate wires.

## Transfer of the interval method

The [interval manuscript](../interval/interval.pdf) uses agreement rows of two endpoints to prove a bound that holds for a large set of completions. In this study we selected rows from unrelated truth tables. We chose symmetric threshold functions, affine parity functions, and graph edge predicates, then tested two members of each family. To compress a sample, we removed a row whenever an exhaustive search still excluded the prescribed gate budget. Repeating rows formats the sample for the Lean certificate. Each of the three formalized samples fits all false/true comparisons in 32 pairs.

| Specification | Rows fixed | Binary lower bound | Lean evidence |
| --- | ---: | ---: | --- |
| 2-of-4 threshold | 10 | 7 | `ThresholdFour.binary_lower` |
| Parity on three inputs | 7 | 6 | `ParityThree.binary_lower` |
| Five-cycle edge detection | 10 | 7 | `CycleFive.binary_lower` |

For example, number the vertices of a cycle from 0 to 4 and encode a selected vertex set as an integer. Force output one on rows **11, 13, 21, 22, 26**, and output zero on rows **5, 9, 10, 18, 20**. Lean shows that every completion has binary cost at least seven. The specifications are stated on seven-input functions with the two extra pins set to zero on the sampled rows. Other rows can depend arbitrarily on those pins. An explicit seven-gate circuit computes the entire five-cycle predicate and attains the bound. The 2-of-4 threshold also has a seven-gate completion. The parity witness uses six binary gates and two NOTs. [Checked declarations and experiment](README.md)

## Exactly ten rows are necessary for the five-cycle

Let the vertices in cyclic order be \(a,b,c,d,e\). Adding the chord \(ac\) changes only row 5, the pair \(\{a,c\}\). The modified function is \(b(a\lor c)\lor(c\lor e)(a\lor d)\), which uses six gates. Deleting edge \(ab\) changes only the rows for \(\{a,b\}\) and \(\{a,b,d\}\), numbered 3 and 11. The modified function is \(e(a\lor d)\lor c(b\lor d)\), which uses five gates. Here juxtaposition denotes conjunction.

Rotating these two constructions gives five singleton disagreement sets and five two-element disagreement sets. All ten are pairwise disjoint. A sample that excludes every circuit with six or fewer binary gates must hit every disagreement set. Any choice of nine rows therefore leaves an explicit AND/OR circuit of size at most six consistent with the sample. Together with the ten-row exclusion above, this proves the exact sample minimum. The algorithm that found the packing used a SAT search over candidate samples. Lean checks the ten small circuits and their disagreements directly. [Packing theorem](CyclePacking.lean) · [Two rotated circuit constructions](CyclePackingData.lean)

## The 2-of-4 threshold has a unique smallest certificate

Lean characterizes **all** samples of the four-input table that force seven binary gates for 2-of-4 threshold. As in the other transfer results, the sampled rows have extra pins fixed to zero in the seven-input circuit model. A sample certifies the lower bound exactly when it contains each of the four weight-one rows and the six weight-two rows. Fixing these ten rows suffices, and fixing any additional rows preserves the lower bound.

The necessity argument gives an explicit five-gate completion whenever one required row is absent. To flip the singleton \(a\) alone, use \(a\lor b(c\lor d)\lor cd\). To flip the pair \(ab\) alone, use \((a\lor b)(c\lor d)\lor cd\). Relabeling covers every required row. Both witnesses use only AND and OR. The theorem strengthens the native enumeration of nine-row subsets by identifying which ten rows are required, even for larger samples. [Lean characterization](ThresholdBoundary.lean) · [Axiom report](threshold-boundary.log)

The necessity argument extends to every arity \(n\ge3\). Write \(s_n\) for the exact cost of 2-of-\(n\) in either of two models: AND/OR alone, or AND/OR with free complements. To accept one extra singleton, take the OR of its pin and the threshold on the other \(n-1\) pins. To reject one pair, merge its two inputs by OR and apply the threshold to the resulting \(n-1\) inputs. Each modified table differs on just the chosen row and costs at most \(s_{n-1}+1\).

The standard gate-elimination argument for threshold gives \(s_n\ge s_{n-1}+2\). In a minimum circuit the first binary gate reads two distinct inputs. Both inputs cannot occur exclusively at that gate, since they have three distinct cofactors on the remaining inputs and the gate conveys only one bit. Set to zero an input that occurs in two or more gates. Each gate that directly reads it simplifies to a constant or a wire, with its sign absorbed into later uses when complementation is free. The restricted function is 2-of-\((n-1)\). Thus in either model a sample that proves the full threshold cost must include all \(n+\binom{n}{2}\) boundary rows. In the monotone model this set also suffices because every monotone function that agrees on the boundary agrees everywhere. This is a general paper argument. The arity-four Lean proof additionally certifies sufficiency against circuits with free complements. [Boppana and Sipser, threshold gate elimination](https://www.cs.umd.edu/~gasarch/BLOGPAPERS/boppana_sipser.pdf#page=12)

## Adding one labeled row can raise the lower bound by one gate

Suppose a sample forces at least \(k>0\) binary gates and fixes a pin to zero in every sampled row. Choose one sampled row and add the row obtained by setting that pin to one, with the opposite label. Every matching circuit now depends on the pin. Fixing it to zero recovers the original sample and eliminates at least one gate. A circuit with an output consisting solely of this pin or its complement would be constant on the zero face, which the original positive lower bound rules out. The same argument works with the roles of zero and one interchanged. [Lean lifting lemma for seven-input samples](PartialExtension.lean)

Apply the lemma to the four-cycle viewed as the complete bipartite graph \(K_{2,2}\). Start with false rows 5 and 10 and true rows 6 and 9. Add one left vertex and two right vertices. Set an added vertex to one beside the old false row containing both vertices of the opposite part. This adds true rows 26, 37, and 69 and forces six gates. The OR of each part followed by an AND gives a six-gate completion. Removing any one of the seven rows admits a completion using at most five gates. For a removed false row, take the OR of the part represented by that row. For a removed true row, drop a vertex that is indispensable only for that row. [Lean lower bound and circuits](BipartiteRows.lean)

The construction works for \(K_{m,n}\) with \(m,n\ge2\). Start from the four rows above and add one row per new vertex by the same rule. This gives \(m+n\) rows that certify the full \(m+n-1\) gate cost. The deletion witnesses extend as well. This general statement follows from the restriction argument. The Lean instance uses \(m=3\) and \(n=4\). The global minimum number of rows for larger complete bipartite graphs remains open here.

## Three-input parity costs four gates on any six rows

The full three-input parity table costs six binary gates. Seven rows already force that cost. The Lean certificate omits row zero, and flipping the appropriate input bits and the output sign moves the omitted row to any point of the Boolean cube. The full-table cost is the three-input case of Schnorr's parity bound. [Schnorr's bound in Jukna, Theorem 1.29](https://web.vu.lt/mif/s.jukna/boolean/bool-V7.pdf#page=46)

For every choice of exactly six rows, the cost with free complements is exactly four. Lean checks that every circuit of size at most three disagrees with parity in at least three places. The proof checks programs on signed truth-table columns and proves that the enumeration covers shared AND/OR circuits. An omitted pair has Hamming distance one, two, or three. For the representative pairs \(\{0,1\}\), \(\{0,3\}\), and \(\{0,7\}\), the completions are respectively \(\neg(a\oplus(bc))\), \(\neg(c(a\oplus b))\), and \(\neg(ab\lor c(a\lor b))\). The first two use one gate and a three-gate XOR. The last uses four AND/OR gates as written. Permuting inputs and changing input and output signs covers every other pair. Lean checks that these formulas cover all 28 choices. [Lean lower bound and explicit formulas](ParitySixRows.lean)

## Deletion can stop above the global minimum

For a four-cycle, one deletion order retained four rows. A second order retained five. Lean's direct enumeration of two-gate signed circuits verified both exclusions and that every single-row deletion from either sample admits a circuit at the tested budget.

| Four-cycle sample | False rows | True rows |
| --- | --- | --- |
| Four rows | 5, 10 | 6, 9 |
| Five rows | 5, 10 | 7, 9, 14 |

There is a general reason the four-row example is sample-minimal. Given three distinct inputs, either their labels are constant or one label is exceptional. Choose one literal that separates the exceptional input from each of the other two. A conjunction of the literals singles out that input, with a free output complement if its label is zero. Lean verifies this construction for arbitrary input types in `ThreeRows.at_most_one_binary`. Together with the checked two-gate exclusion this certifies the four-row minimum. The five-row sample is a counterexample to the claim that every sample left by greedy deletion has globally minimum cardinality. [Lean enumeration](CycleFourGreedy.lean) · [Axiom reports](four-cycle.log)

## Scope and prior work

The partial minimum circuit size problem already formalizes synthesis from incomplete tables. Exact synthesis with don't-care assignments also has a substantial literature. Sasao studies reconstruction accuracy for incompletely specified logic functions under sum-of-products minimization, including symmetric thresholds. Our measurements are sharp exclusions for multilevel circuits that can share wires. For a fixed gate budget, a sample that excludes all smaller circuits specifies a target outside the class of circuits within budget. This connects the sample-size question to extended teaching dimension. A prior public exploratory solver run reported the full-table seven-gate minimum for the five-cycle. The global row minima of the larger threshold and parity instances are still open in this study. [Hirahara, Partial MCSP](https://eccc.weizmann.ac.il/report/2022/119/) · [Reichl, Slivovsky, and Szeider, QBF-based exact synthesis](https://doi.org/10.1609/AAAI.V37I4.25524) · [Sasao, reconstructable logic functions](https://doi.org/10.1587/transinf.2023LOP0001) · [Hegedűs, generalized teaching dimensions](https://doi.org/10.1145/225298.225311) · [Exploratory five-cycle synthesis, angle 4](https://explorer.imd.fun/jobs/cb7a2673-3b08-4117-84df-62ab2f0e1d8a)
