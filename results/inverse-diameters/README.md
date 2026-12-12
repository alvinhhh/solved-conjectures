# Maximizing diameters for the inverse connective eccentricity index

[Catalogue](../../README.md) · [Proof](PROOF.md) · [Lean theorem](../../lean/InverseSelection.lean) · [Classifier](classify.py) · [Independent checks](verify.py)

**✅ Fully Lean verified · Unrefereed · 11 December 2026**

**Answer.** For every $n>\Delta\geq4$, at most **nine distinct candidate diameters** suffice to find every diameter of a maximizing tree, including ties. The objective is the sum of eccentricity divided by degree over all vertices. The degree constraint is an equality.

A quadratic upper bound is tight up to the path parity term at every second block boundary. This leaves two adjacent blocks. Within a block the two-step score difference is strictly concave, so five locations cover every maximum. If both lists have five entries, they share a boundary. The cutoff in each block can be written using a cubic root or found by binary search. The latter uses at most $4(\lfloor\log_2(\Delta-2)\rfloor+1)+2$ integer sign tests in total, separate from comparing the final scores.

## Question and scope

Darja Rupnik Poklukar, [*Extremal Trees for Degree-Eccentricity Indices*, arXiv:2612.16448v1](https://arxiv.org/abs/2612.16448v1), 10 December 2026, [§7, p. 14](https://arxiv.org/pdf/2612.16448v1#page=14), gives the explicit classification of maximizing diameters for this index at $\Delta\geq4$ as the first direction for further work. It is an unnumbered research question. The trees have $n$ vertices and maximum degree exactly $\Delta$.

[Theorem 4.6](https://arxiv.org/pdf/2612.16448v1#page=8) reduces the global question to canonical caterpillars. [Proposition 5.1](https://arxiv.org/pdf/2612.16448v1#page=10) supplies the score, and [Theorem 6.1](https://arxiv.org/pdf/2612.16448v1#page=12) gives at most four candidates when $\Delta=3$. For higher degrees, the earlier characterization compares a feasible interval of diameters. Our contribution is the bounded list and the explicit tie-preserving rule over the whole higher-degree range.

Kelvin Huynh, [*Exact Bounds for the Degree-Eccentricity Index in Trees of Fixed Maximum Degree*](https://doi.org/10.5281/zenodo.24886314), 6 December 2026, Theorem 1 and Appendix A, gives finite optimization by diameter for a wider range of exponents. Theorems 2 and 3 also treat special cases. That work already addresses the general bounds sought in [Casselgren and Masre, Problem 3.1](https://ajc.maths.uq.edu.au/pdf/88/ajc_v88_p212.pdf#page=8). The new rule avoids an order-dependent list for the inverse connective eccentricity index. It makes no claim of being the first finite algorithm or of maximizing over all trees when the diameter is externally fixed.

**Prior work checked on 12 December 2026 UTC.** The search included the [arXiv version history](https://arxiv.org/abs/2612.16448), citing works, title and terminology searches in OpenAlex, Zenodo and DataCite, MathOverflow and Mathematics Stack Exchange, GitHub and the [reference catalogue](https://github.com/1337isnot1337/solved-conjectures). We found no earlier uniform bounded candidate rule covering all these parameters. The source is recent and citation indexes can lag. This result is unrefereed.

## Use the rule

From this directory with Python 3.10 or later, run

```sh
python3 classify.py 36 4
```

The output lists the candidates, scores as exact fractions, and all winners. The example gives diameters $31$ and $33$, each at score $516$. The classifier uses only the Python standard library.

## Verification

The proof uses Lean 4.35.0. Its 106 audited declarations depend only on the standard axioms `propext`, `Classical.choice` and `Quot.sound`. [InverseSelection.lean](../../lean/InverseSelection.lean) contains the theorem `InverseIndex.diameter_rule`. It proves nonemptiness, the nine-row bound, a bound on the two cutoff searches, and the equivalence between output membership and existence of a globally maximizing simple tree on $n$ labeled vertices with that diameter. The theorem `fast_maximizing_diameters` also works on any given finite vertex set. The example with nine rows is checked by kernel reduction.

The [geometry](../../lean/InverseGeometry.lean) and [profile](../../lean/InverseProfiles.lean) proofs connect path data to actual finite trees. [Transfer](../../lean/InverseTransfer.lean) rules out non-caterpillars, and [allocation](../../lean/InverseAllocation.lean) bounds and realizes the canonical scores. [Localization](../../lean/InverseCandidates.lean) and [the graph theorem](../../lean/InverseDiameters.lean) establish the finite specification. The [binary search](../../lean/InverseSelection.lean) is proved equal to that specification. See [the definitions](../../lean/InverseTree.lean) for the objective and exact degree condition.

From a prepared checkout, run

```sh
cd ../../lean
lake env python3 -B check.py InverseSelection
```

See the [Lean setup](../../lean/README.md) for the pinned dependencies. Lean verifies its own integer search and rational score table. The real-root alternative in the proof, the Python implementation and its runtime are outside the formal claim.

For the separate Python checks, return to this result directory. In an environment with Python 3.13, the tested dependency can be installed with

```sh
python3 -m pip install 'networkx==3.7'
python3 verify.py
```

The verifier compares the rule against direct vertex sums for all 4,278 valid pairs through $n=96$ and exact distances on all 703 eligible unlabeled trees through $n=12$. It tests ties, block boundaries, sign changes, and a 2,049-bit degree. These are regression checks. No finite test supplies a hypothesis of the Lean proof.

AI systems derived the selection rule, formalized its proof and independently checked its correspondence with the graph problem.
