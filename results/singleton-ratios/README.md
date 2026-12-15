# The growth constant for reduced polymatroids is infinite

[Catalogue](../../README.md) · [Proof](PROOF.md) · [Lean reproduction](../../lean/README.md) · [Exact checks](verify.py)

**✅ Fully Lean verified · Unrefereed · 15 December 2026 UTC**

A polymatroid on a finite set $N$ is a real-valued monotone submodular function $f$ on its subsets with $f(\varnothing)=0$. Write $f(a)$ for $f(\{a\})$. It is **$a$-reduced** if every decomposition $f=g+h$ into polymatroids with $h(a)=0$ forces $h$ to vanish. For $|N|=n$, let $\lambda_n$ be the supremum of $f(b)/f(a)$ over such $f$, all $a$ with $f(a)>0$, and all $b\in N$.

[Tony Newton, §6 and (3.4)](https://doi.org/10.5281/zenodo.24517251) asks whether the exponential growth constant is finite. **It is infinite.**

$$
\lim_{n\to\infty}\lambda_n^{1/(n-1)}=+\infty,\qquad
\lim_{n\to\infty}\frac{\log\lambda_n}{n-1}=+\infty.
$$

In fact, for every $n\ge16$ an extreme ray with $f(a)=1$ and $b\ne a$ achieves at least

$$
\left(\frac n{16}\right)^{\lfloor n/4\rfloor-3}.
$$

The construction first encodes binary linear equations by subsets at the cap of a truncated weighted sum. A sign table of power-of-two order $m$ then gives a chain in which each step multiplies a coordinate by $m/4$. This supplies the lower bound without any enumeration of polymatroids.

## Earlier results and scope

[László Csirmaz, §4](https://www.mdpi.com/2227-7390/14/12/2223#sec4-mathematics-14-02223) asked about at least exponential growth and a separate reduction property of his entropy construction. Earlier work by [Newton, 24 November 2026](https://doi.org/10.5281/zenodo.24517251), [Newton, 25 November 2026](https://doi.org/10.5281/zenodo.24540996) and [Zixuan He, 13 December 2026](https://doi.org/10.5281/zenodo.25142870) treats both questions, including a product bound giving exponential growth. Newton's second note leaves the finiteness of the normalized logarithm in (8) open in §6. He gives the root limit in (12), allowing infinity. These are two forms of the same remaining question.

The result here rules out any upper bound $2^{O(n)}$. It leaves open a matching general upper bound, including whether $\lambda_n\le 2^{O(n\log n)}$. The [written supplement](PROOF.md#sharper-bounds-and-the-truncated-class) derives $\log_2\lambda_n\ge \tfrac12 n\log_2 n-O(n)$ and identifies the exact maximum within the truncated modular class. These additional statements have written proofs only. The construction draws on classical extremality and inverse-matrix results detailed there. No claim of priority for those ingredients is intended.

A search on 15 December 2026 covered the source papers, related work on convex measure games and ill-conditioned matrices, public proof catalogues and deposited preprints. Earlier work supplies the large inverse matrices and criteria for extreme rays. We found no earlier determination of this growth constant. Indexing delays and gaps in citation coverage leave priority uncertain.

## Formal scope

* [SingletonModel](../../lean/SingletonModel.lean) defines real polymatroids, reduction and extreme rays. A zero singleton is equivalent to independence of that coordinate by monotonicity and submodularity.
* [SingletonInverse](../../lean/SingletonInverse.lean) realizes the absolute coordinates of $M^{-1}v$ simultaneously for every invertible binary matrix $M$ and binary vector $v$.
* [SingletonGrowth](../../lean/SingletonGrowth.lean) proves the displayed finite bound and stronger explicit witnesses for any fixed exponential base.
* [SingletonLimit](../../lean/SingletonLimit.lean) defines the supremum in the extended nonnegative reals and proves both limits. It uses the natural logarithm. Changing to base two divides by a positive constant.

For reproduction, follow the [Lean instructions](../../lean/README.md). Run `lake env python3 -B check.py SingletonLimit` in `lean`. Running `python3 -IB verify.py` in this directory checks every invertible binary system of orders one through three with all binary right hand sides, followed by blocks on 8, 16, 32 and 64 elements. These examples use rational elimination and are independent of the limit argument.
