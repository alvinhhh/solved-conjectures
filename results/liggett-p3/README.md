# A strictly log-concave sextic that resists cubic factorization

[Catalogue](../../README.md) · [Proof](PROOF.md) · [Sextic in Lean](../../lean/LiggettSix.lean) · [Quartic in Lean](../../lean/LiggettFour.lean) · [Arithmetic check](verify.py)

**✅ Fully Lean verified · Unrefereed · 12 December 2026 UTC**

**Question.** Let $f(x)=\sum_{i=0}^n c_ix^i$ have strictly positive real coefficients. [Thomas M. Liggett, *Approximating multiples of strong Rayleigh random variables* (2021), §4, Conjecture 6](https://celebratio.org/Liggett_T/article/858/) asks whether

$$
c_i^2 \ge \sqrt2\,c_{i-1}c_{i+1}\qquad (1\le i<n)
$$

forces $P_3$. Section 1 defines $P_j$ by a factorization into polynomials of degree at most $j$ with positive coefficients.

**Answer.** No. All five inequalities are strict for

$$
(100x^2-x+100)(50x^2+39x+60)(50x^2+106x+65).
$$

Even allowing zeros among the coefficients of the factors, no such factorization exists. The first quadratic has mixed signs and must divide one of the factors. The only way to enlarge it to a cubic would introduce a real root, but the sextic has none. The degree limit matters. Multiplying the first two quadratics gives a quartic with strictly positive coefficients.

**Alternative condition.** The conjecture also suggests $c_{i-1}c_{i+1}\ge a c_{i-2}c_{i+2}$ for some $a$. No fixed real $a$ suffices. For $b=\max\{a,2\}$ the quartic $1+bx+x^2/4+bx^3+x^4$ has separated ratio $b^2>a$ at its only in-range index and fails $P_3$.

## Scope and prior work

The conjecture states an inequality for general positive coefficients. Liggett's preceding examples use equal adjacent ratios and equal endpoint coefficients. The restricted equal-ratio family and the paper's questions about rounded random variables remain outside these conclusions.

- [Handelman, Theorem 1.6](https://arxiv.org/abs/1009.6022) gives a sharp half-plane criterion at the real root of $t^3-t^2-1=0$, approximately $1.46557$, above $\sqrt2$. A right-half-plane root alone would leave room for a nonnegative cubic factor. Our example also has no real roots, which rules out that possibility.
- [Zhi, Noda, Kai and Liu (1999), Lemma 14](https://www.kurims.kyoto-u.ac.jp/~kyodo/kokyuroku/contents/pdf/1085-21.pdf#page=6) and [Xia and Yang (2004), §2, case (3)](https://doi.org/10.1016/j.camwa.2004.08.007) already give quartic irreducibility criteria that cover the entire auxiliary family. In Xia and Yang's [coefficient test](https://math.pku.edu.cn/teachers/xiabc/html/papers/CAM04.pdf), substitution gives discriminant $(b^2+7)^2(81/16-4b^2)$, Hurwitz determinant $-7b^2/4$, and two further quantities both equal to $1-3b^2/4$. All are negative. We give an elementary proof and apply this known obstruction to the alternative inequality.
- [Tang and Tang, §4](https://arxiv.org/abs/1908.10024) discuss positive factorization for rounded Poisson binomial variables. Their example separating two factorization properties has adjacent ratios below $\sqrt2$.

**Literature check, 12 December 2026 UTC.** Searches before and after finding the example covered the article and related survey, arXiv, indexed references, mathematical forums, DataCite, Zenodo, GitHub issues and selected repository catalogues, including the [reference catalogue](https://github.com/1337isnot1337/solved-conjectures/tree/080f6dbb8651f7b48dcdc600b2a7ac0d657a94d5). Terms included the article title, “Liggett”, “Conjecture 6”, “positive factorization”, “binding polynomials”, “p-irreducibility”, “Hurwitz” and “log-concavity”. We found no prior answer to this precise implication. Unindexed and recent work may be missing.

## Verification

In the Lean sources, `P3` permits all finite lists of factors with **nonnegative** coefficients. `LiggettSix.counterexample` proves the negation of the main implication even with this extra freedom. `witness_log_concavity` proves the strict bound, and `no_uniform_constant` treats every real constant in the alternative inequality. Neither proof relies on numerical root estimates or on external computations.

After fetching the [pinned dependencies](../../lean/README.md), run from the repository root

```sh
(cd lean && lake env python3 -B check.py LiggettFour)
python3 -B results/liggett-p3/verify.py
```

The first command rebuilds both modules, audits the named declarations and replays them in Lean's kernel. They use only `propext`, `Classical.choice` and `Quot.sound`. The second command independently multiplies the quadratics and verifies the five strict inequalities and discriminants with integer arithmetic.

AI systems found the examples, developed and formalized the proofs, and performed independent checks.
