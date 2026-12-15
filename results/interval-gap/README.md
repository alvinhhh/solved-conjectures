# Can two and three optimal centers both meet the gap?

[Catalogue](../../README.md) · [Proof](PROOF.md) · [Lean sources](../../lean/README.md)

**✅ Fully Lean verified · Unrefereed · 15 December 2026 UTC**

**Open 3.18 has a negative answer.** Fix real $a<b<c<d$ and $0<p<1$. Draw uniformly from $[a,b]$ with probability $p$ and from $[c,d]$ otherwise. Minimize expected squared distance to the nearest of at most $n$ real centers.

If **any** optimal pair meets $(b,c)$, **no** optimal triple has a point in each of $[a,b]$, $(b,c)$ and $[c,d]$. The two optima need not be unique. Their gap points could have been different.

## Question and earlier results

Barua, Fernandez, Gomez, Lopez and Roychowdhury pose [Open 3.18 on p. 1468](https://link.springer.com/content/pdf/10.1007/s40065-025-00557-5.pdf#page=18) of [*Quantization for the mixtures of uniform distributions on connected and disconnected line segments*](https://doi.org/10.1007/s40065-025-00557-5), Arabian Journal of Mathematics 15 (2026), 1451–1470, published online 13 September 2025. The corresponding question is [Open 3.9 in arXiv v5, p. 17](https://arxiv.org/pdf/2203.12664v5#page=17). Propositions 3.20 and 3.21 in the journal use **different** values of $p$, respectively $51/500$ and $225/500$. Remark 3.22 asks about the same law.

Journal Open 3.17 fixes the intervals to $[0,1/3]$ and $[2/3,1]$. Conjecture 3.19 predicts its negative answer. Both follow by substitution, and both were already settled by [the SCOPE result of 13 October 2026](https://github.com/SCOPE-Science/SCOPE2026/blob/213b68b61c092f4355816dd0f2f5120641e70332/2026/10/13/a-separation-barrier-for-gap-bridging-three-means-of-uniform-mix--77035af9f95b/RESULT.md). That result excludes the three-center configuration on its own when the intervals have equal length $L$ and their gap is at least $L/\sqrt 2$. The argument here uses the two-center optimum to cover all lengths and all positive gaps. No claim of historical priority is made. The separate eventual-separation question 3.16 is outside the scope of this result.

## Verification

[GapModel.lean](../../lean/GapModel.lean) integrates the pointwise minimum of squared distances. The coordinates on the intervals are $b-x$ and $c+x$, with $x$ measured from the two inner endpoints. The densities are $p/(b-a)$ and $(1-p)/(d-c)$. Every tuple of competing real centers is allowed, including repetitions, so every nonempty set of at most the prescribed size is represented. Even if competitors are required to have exactly that size, one can add distinct centers to any smaller set without increasing its loss.

[GapCells.lean](../../lean/GapCells.lean) computes the clipped Voronoi cuts. [GapAssignment.lean](../../lean/GapAssignment.lean) bounds the loss by the cost of any fixed assignment of the indicated form. [GapBalance.lean](../../lean/GapBalance.lean) derives the restrictions from two centers. [GapExclude.lean](../../lean/GapExclude.lean) rules out the triple in one orientation. [GapAnswer.lean](../../lean/GapAnswer.lean) proves the reflection identities and the final theorem `IntervalGap.open_318`. See [reproduction instructions](../../lean/README.md) and the [declaration list](../../lean/proofs.json).

Lean proves the integral formulation above. The identification with the paper’s probability and finite-set notation is explained here. To check the complete import tree, run `lake env python3 -B check.py GapAnswer` in the repository’s `lean` directory.

For a separate finite arithmetic check run `python3 -IB verify.py` in this directory. The [script](verify.py) partitions the original intervals at all pairwise bisectors and checks the integral formulas and comparison bounds. The universal result uses no grid search.
