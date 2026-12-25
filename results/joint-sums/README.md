# Majorization does not order the path of weighted sums

[Catalogue](../../README.md) · [Proof](PROOF.md) · [Lean source](../../lean/JointSums.lean) · [Rational checks](verify.py)

**✅ Fully Lean verified · Two-coordinate counterexample · Unrefereed · 25 December 2026 UTC**

[Zeng, Zou, Su and Hu, §6, equation (6.2)](https://arxiv.org/pdf/2511.00764v2#page=26) ask whether majorization of decreasing nonnegative weight vectors orders the joint laws of the reverse partial sums of iid variables in their class $\mathcal H$. **The answer is no, even with two positive weights and a smooth density on the positive half-line.**

Take iid $X,Y$ drawn from an equal mixture of two Lomax laws of shape one and scales $1/10000$ and $1$. Let $P_a$ be the probability that $aX\le1/100$ and $aX+(1-a)Y\le1$. The proposed stochastic order implies $P_{1/4}\ge P_{1/3}$. Instead $P_{1/3}-P_{1/4}>27/10000$. There is no contradiction with the scalar comparison for the total sum in the paper's Theorem 2.4.

The [written proof](PROOF.md) also gives a single law in $\mathcal H$ for which joint order is equivalent to coordinatewise comparison of strictly positive weights in every dimension. Thus distinct positive weight vectors with equal totals always give incomparable paths for that law. The restriction to positive weights matters.

## Scope and verification

* The question and Definition 2.2 refer to [arXiv:2511.00764v2](https://arxiv.org/abs/2511.00764v2). The precise wording in the [journal edition](https://doi.org/10.1007/s10479-026-07354-z) has not been checked. A limited search found no earlier resolution of (6.2). This is not a claim of priority.
* [Chen, Lin and Wang, Theorem 4 and Example 7](https://arxiv.org/pdf/2606.22884v2#page=30) address the separate question about value-at-risk in the same section. Their examples use heterogeneous laws. Equation (6.2) concerns a joint order for identically distributed variables.
* The [formal proof](../../lean/JointSums.lean) constructs the probability law and the iid product measure. `JointSums.in_class` verifies positivity, nondegeneracy and the inverted-tail concavity condition. `JointSums.gap` and `JointSums.counterexample` certify the strict gap and the failure for the two-variable formulation directly below (6.2). The proof uses Borel lower sets for the usual stochastic order. The all-dimensional theorem is a written result.
* See the [Lean instructions](../../lean/README.md) for a full check. From this directory, `python3 -IB verify.py` checks the two rational rectangle bounds and refines them by conditioning on the first draw.

Run both checks from the repository root.

~~~sh
(cd lean && lake env python3 -B check.py JointSums)
python3 -IB results/joint-sums/verify.py
~~~
