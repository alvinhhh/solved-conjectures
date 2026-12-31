# Where is a competitor most likely to finish?

[Catalogue](../../README.md) · [Proof](PROOF.md) · [Mode criterion in Lean](../../lean/RankShape.lean) · [Exact examples](verify.py)

**🟡 Partial Lean · Unrefereed · 31 December 2026 UTC**

In a Plackett–Luce ranking, each competitor has a positive weight. Choose first place with probability proportional to weight, remove the winner and repeat. Pick any one competitor and list the probabilities of finishing first, second, and so on.

**Those probabilities are unimodal.** Unless all weights agree, the most likely finish is either a single place or two consecutive places. With equal weights every place is equally likely.

The tie can occur even with distinct weights. Against opponents of weights $3$ and $8$, a competitor of weight $7$ has finishing probabilities
$$
 \left(\frac7{18},\ \frac7{18},\ \frac29\right).
$$
The first two places tie for the maximum.

## How the proof works

Give each competitor an independent exponential clock with its weight as the rate. The order of the rings has exactly the required law. Now vary the rate of the chosen competitor and compare the probabilities of two consecutive finishes. They trade places at a threshold.

The hard part is proving that the thresholds come in order. Deleting a competitor changes both probabilities, so the [proof](PROOF.md) studies a family of higher differences together. A differential equation rules out a first failure of the required monotonicity. Once the thresholds are ordered, the sequence can change from rising to falling only once.

## Source and scope

[Dylan Ireland (2026), p. 2](https://hexagonmath.org/pdf/2612.10711v1#page=2) asked whether this holds for arbitrary positive weights. His [paper and source](https://github.com/dylanireland/exponential-spacings-covariance/blob/fe7b4cff981513e1f463cc57ae44fa0c4d25e223/paper.tex) prove unimodality through four competitors. His Theorem 4 shows that the general result also implies the nonnegative covariance conjecture for exponential spacings.

A search on 31 December 2026 UTC for revisions, related ranking models and results on the ranks of exponential variables found no earlier proof for arbitrary population size. The theorem concerns one competitor's distribution. It makes no assertion about the shape of the joint distribution of all ranks.

## Verification

[RankShape.lean](../../lean/RankShape.lean) proves the finite-sequence argument. Given the adjacent comparisons and the order of the thresholds, it identifies the modes, proves unimodality, and handles reversal from the number of surviving opponents to the finishing position. Strict threshold order gives the one-place or two-place conclusion. The file also treats a common threshold. The probability representation and the analytic proof of threshold order remain in the written argument.

After the [Lean setup](../../lean/README.md), run these commands from the repository root.

```sh
(cd lean && lake env python3 -B check.py RankShape)
python3 -IB results/exponential-ranks/verify.py
```

The script computes small rank distributions in two ways, by following the draws and by integrating the expansion for the surviving clocks. It also checks deletion identities and equal-rate formulas using rational arithmetic.
