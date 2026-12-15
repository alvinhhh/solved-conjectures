# When does every larger redundancy allocation work?

[Two exponential rates](../README.md) · [Proof](PROOF.md) · [Lean reproduction](../../../lean/README.md) · [Exact checks](verify.py)

**Supplement · Unrefereed · 15 December 2026 UTC**

Lean verifies the sharp derivative comparison, its integer criterion and the failure witnesses. The passage from derivatives to densities almost everywhere is explained in the [proof](PROOF.md).

A two-site series system operates while each site has a working component. All components have independent lifetimes with a common absolutely continuous distribution. Write $T(a,b)$ for the lifetime when the two sites contain $a$ and $b$ components, **including the originals**.

Fix integers $1\le a\le b$ and $c\ge a$. The new sizes are $c,d$, where $d\ge c$ and $c+d\ge a+b$. Does $T(a,b)\le_{\rm lr} T(c,d)$ hold for **all** such $d$ and every common lifetime law as above?

## Exact test

If $c\ge b$, the answer is yes. Otherwise put $h=b-a$, $j=c-a$ and $k=b-c$. The answer is yes exactly when

$$
(hk)^h k^a \ \le\ \big((a+b)(b-j)\big)^h j^a.
$$

This requires integer arithmetic only. If the test fails, **every sufficiently large** $d$ fails already for uniform lifetimes on $[0,1]$. A failed test need not exclude each individual $d$. Here likelihood-ratio order means that the ratio of the new density to the old one is nondecreasing, with the usual cross-product interpretation at zeros.

For example, starting from $(2,5)$ and choosing $c=3$ gives $6^3\cdot 2^2=864<28^3=21952$. Every $d\ge4$ works, however large.

## The conjecture and the added classification

[Jiantian Wang, *Comparison of Redundant Components Allocation Policies in Series Systems*](https://www.naturalspublishing.com/files/published/6x62r38mi4ii65.pdf#page=5), J. Stat. Appl. Pro. Lett. 2 (2015), 183–189, asks on p. 187 whether the order always holds in two cases. The first starts with equal sizes and does not reduce either site's size, so $a=b\le c\le d$. This holds, also by the paper's Corollary 4.1. The second starts with $a<b$ and requires $a<c$, $c\le d$ and $a+b\le c+d$. It fails. The test gives the exact domain of this guarantee for fixed $a,b,c$, an additional classification beyond the yes-or-no conjecture.

In the notation of [§3, p. 185](https://www.naturalspublishing.com/files/published/6x62r38mi4ii65.pdf#page=3), the policy counts redundancies, so $a=k_1+1$ and $b=k_2+1$. Changing the policy $(12,20)$ to $(13,40)$ makes the density ratio decrease between $3/4$ and $4/5$ under uniform lifetimes. The same numbers work if read directly as the exponents used in §4. The counterexample also contradicts equation (1.3) for general systems at two sites.

## Prior work

The negative answer alone follows from the [earlier comparison of exponential maxima at rates $(27,38)$ and $(28,50)$](https://github.com/alvinhhh/solved-conjectures/blob/4dc368c3f9f1ae4fea24887f10077748f20da043/results/critical-direction/EXAMPLE.md) under the decreasing transformation $x\mapsto-\log x$. The sharper assertion fixes the starting pair and $c$ and decides the entire admissible range of $d$ at once. [Wang and Cheng, Theorem 2.1](https://www.columbia.edu/~bc2159/LRO2.pdf#page=5) compare specified directions. [Wang and Laniado, Statistics & Probability Letters 102 (2015)](https://doi.org/10.1016/j.spl.2015.03.004) treat a fixed-total allocation model.

The [separate Operations Research Letters article](https://doi.org/10.1016/j.orl.2015.01.012) gives a sufficient region. The [proof](PROOF.md#comparison-with-the-earlier-region) checks that region using the published restatement by Haidari, Sattari and Barmalzan. The full original text was unavailable. No historical priority claim is made.

## Formal scope

[AllocProduct.lean](../../../lean/AllocProduct.lean) computes the actual series failure probability using products of independent component measures. [AllocAnswer.lean](../../../lean/AllocAnswer.lean) proves `SeriesAllocation.exact_test`, `first_clause`, `eventually_uniform` and `counterexample`. The precise comparison uses derivatives of the system CDFs at ordered points of differentiability of the component CDF. For absolutely continuous laws these give the usual density comparison almost everywhere. The theorems make no assertion that derivatives capture singular probability mass.

[AllocCharacter.lean](../../../lean/AllocCharacter.lean) gives the quantile-scale equivalence. [AllocInteger.lean](../../../lean/AllocInteger.lean) removes the logarithms. The [declaration list](../../../lean/proofs.json) includes the reused exponential derivative and direction lemmas. Run `python3 -IB verify.py` in this directory for independent exact checks. The theorem uses no finite search. To reproduce the formal result, run `lake env python3 -B check.py AllocAnswer` in the repository’s `lean` directory after the pinned setup.
