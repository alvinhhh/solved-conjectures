# The worst marginals for limited independence

[Catalogue](../../README.md) · [Proof](PROOF.md) · [Optimizer](PROFILE.md) · [Exact examples](verify.py) · [Lean](../../lean/ProfileCore.lean)

**🟡 Partial Lean · Unrefereed · 31 December 2026 UTC**

Suppose we know how often each element must be selected. We can choose a distribution of random sets, subject to $t$-wise independence, **before** learning which monotone submodular function will score the set. How much of the best possible expected score can we guarantee?

The worst case is asymptotically attained by **equal inclusion probabilities**. In fact, near equality determines their scale and forces nearly all of them to agree at that scale.

## The guarantee

For marginals $p$ let $f^+(p)$ be the maximum expectation with no independence requirement. Let $\beta_t(p)$ be the best fraction of $f^+(p)$ that a single $t$-wise independent law with those marginals guarantees for every nonnegative monotone submodular $f$.

Fix $t\ge2$. Put $s=\lceil t/2\rceil$, $a_*=(2s\,s!/(2s)!)^{1/(s+1)}$ and $\varepsilon=n^{-s/(s+1)}$. Then
$$
 \inf_p\beta_t(p)=1-\frac1e+
 \frac{(s+1)a_*}{2se}\,\varepsilon+o(\varepsilon).
$$
A sequence attains this expansion exactly when, for every fixed $\delta>0$, all but $o(n)$ of the numbers $p_i/\varepsilon$ lie within $\delta$ of $a_*$. For pairwise independence, the worst scale is $1/\sqrt n$ and the correction is $1/(e\sqrt n)$.

The [profile formula](PROOF.md) also gives the correction away from the worst case. For instance, split the elements into three equal groups with probabilities $a_*\varepsilon$, $3a_*\varepsilon$ and $10a_*\varepsilon$. The minimizing test assigns half its weight to each of the first two groups and none to the third. The coefficient of $\varepsilon$ rises from $(1+1/s)a_*/(2e)$ to $(2+1/s)a_*/(2e)$.

## Why the same constant survives

[Reperta Laboratory and Jehu Lara, Theorem 3 and §10](https://hexagonmath.org/pdf/2612.07678v1#page=17) found the equal-marginal constant and asked whether it also governs arbitrary vectors. Their construction starts from random counts, changes the count law while matching moments, and turns counts into subsets. Their §7 and Proposition 18 supply the starting point for our lower bound.

We group comparable probabilities together. The hard part is that the groups matter differently to different objectives. Equality in the leading estimate forces the limiting deficit to be a mixture of exponentials. The [same direction](LIMIT.md) in the count construction controls every member of that mixture. In the other direction, stopping a random prefix by its total inclusion probability gives a test that recovers the same coefficient. The [optimizer](PROFILE.md) links the two bounds.

The order of choices is essential. The theorem concerns one distribution per marginal vector. [Choosing the law after seeing the score](../adaptive-pairwise/README.md) changes the pairwise coefficient.

A search on 31 December 2026 UTC for revisions, papers citing this result and other work on submodular correlation gaps found no earlier proof of the arbitrary-marginal constant or the profile formula.

## Verification

[ProfileCore.lean](../../lean/ProfileCore.lean) checks the finite saddle comparison for rational data. Given the cutoff and normalization equations, it proves that the proposed weights minimize the cost and that projecting a competing vector onto the proposed one gives a sufficient lower bound. Existence of the cutoff, the limit argument, stability and the probability estimates are proved in writing.

From the repository root, run `(cd lean && lake env python3 -B check.py ProfileCore)` with the [pinned dependencies](../../lean/README.md). From this directory run `python3 -IB verify.py` and `python3 -IBO verify.py` with Python 3.10 or later. The script uses rational arithmetic on 32 finite profiles, including the three-group example above. The proof of the limit uses no numerical evidence.
