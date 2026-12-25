# Convex order along one-sided stable branches

[Catalogue](../../README.md) · [Proof](PROOF.md) · [Endpoint estimates](BRANCH-ENDS.md) · [Changing the power](POWER-PATH.md) · [Lean theorems](../../lean/BranchPath.lean) · [Exact tests](verify.py)

**🟡 Partial Lean · Unrefereed**

[Thomas Simon, *Comparing Fréchet and positive stable laws*, §7, p. 26](https://arxiv.org/pdf/1310.1888v2#page=26) asks for a path of one-sided stable branches with decreasing variability in convex order after normalization. The graph must connect $(1,0)$, $(H,1/2)$ and $(1,1)$ in $(\alpha,\rho)$ coordinates for each $1<H<2$. Simon calls this an “Asian subroof” and asks what happens “inside the roof”. The distinction between strict and weak inclusion matters. We use the branch conditioned to be positive and divide by its mean.

**If contact with the boundary is allowed, such a path exists. If it must descend strictly inside the admissible region, no such path exists.** In fact, if $H$ is the maximum height, the entire right half is forced. It stays at height $H$ until $\rho=1/H$, then follows $\alpha=1/\rho$. The corners are limits of parameters. There is no integrable law that can be put at the left corner in this convex ordering.

For any two admissible points with $1<\alpha_i\le2$ and $\rho_1\le\rho_2$, the normalized second branch is smaller in convex order precisely when
$$
 \alpha_1\le\alpha_2 \quad\text{or}\quad \alpha_2\rho_2=1 .
$$
In these cases multiplying the second branch by an independent positive random variable of mean one gives the first in distribution. The [proof](PROOF.md) also characterizes when such a multiplier exists, without prescribing the order of the two positivity parameters. Convex order alone in the reverse direction is left open.

[Simon, Proposition 7](https://arxiv.org/pdf/1310.1888v2#page=24) supplies the branch factorization. The right boundary comparison is already in his Theorem B. [Castillo, Ferreira and Simon, Lemma 1](https://arxiv.org/pdf/2512.04940v2#page=5) and their [proof of Theorem 1(a)](https://arxiv.org/pdf/2512.04940v2#page=6) give the multiplier argument and its right boundary specialization. The pairwise criterion explains exactly when comparisons extend to the interior.

## Verification

[BranchAnswer](../../lean/BranchAnswer.lean) proves `BranchOrder.ordered_iff` and `BranchOrder.factor_iff`. [BranchPath](../../lean/BranchPath.lean) proves `BranchOrder.arc_order` and `BranchOrder.forced_right`. These theorems assume [a family of log-laws with specified convolution and moment properties](../../lean/BranchFrame.lean). The stable-law instance, including the exponential identity that checks these assumptions, is a written proof. The endpoint estimates and power transformation are also written results.

From the repository root run `(cd lean && lake env python3 -B check.py BranchPath)`. In this directory run `python3 -IB verify.py` to check the gamma-factor cancellations and parameter inequalities on 4,096 ordered pairs and 7,936 comparisons along the two paths. These finite checks supplement the proofs.
