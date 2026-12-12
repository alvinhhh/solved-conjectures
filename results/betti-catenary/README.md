# The two catenary degrees can differ at a Betti element

[Catalogue](../../README.md) · [Proof](PROOF.md) · [Lean statement](../../lean/BettiAnswer.lean) · [Independent check](verify.py)

**✅ Fully Lean verified · Unrefereed · 11 December 2026**

The formal proof uses the least connecting threshold with the definitions on pages 15–16.

## Question and answer

Sogol Cyrusian, Alex Domat, Eric Ren and Mayla Ward, [*t-Delta Sets of Numeric Semigroups*](https://vadim.sdsu.edu/reu/2023-3.pdf#page=30), SDSU REU report, 4 August 2023, §2.7, Conjecture 2. Must the two $p$-catenary degrees agree at every Betti element of a numerical semigroup?

**No.** In $\langle4,6,7,9\rangle$ the element $18$ has four factorizations. One is isolated in the graph of shared supports, so $18$ is Betti. Measuring each factorization before removing the common part of a pair gives a different connectivity threshold from measuring the residual vectors.

| Parameter | $c_p(18)$ | $c'_p(18)$ |
|---|---|---|
| $0\le p\le 1$ | $3^p$ | $2^p+1$ |
| $1<p<\infty$ | $(2^p+1)^{1/p}$ | $3$ |
| $p=\infty$ | $2$ | $3$ |

The same example works at every parameter except $1$. The support case $p=0$ already refutes the claim. The [proof](PROOF.md) explains the different convention for infinity on page 56.

## Earlier work

The report states equality of two global suprema in Theorem 2.3.17. [O'Neill, Ponomarenko, Tate and Webb](https://arxiv.org/pdf/1506.07587#page=3) study the classical catenary degree, where these weights agree edge by edge. The [later paper on support and maximum lengths](https://arxiv.org/abs/2503.12241) studies length sets and their gaps. The conjecture addressed here comes from the 2023 report.

The contribution is the explicit failure of pointwise equality and the degree formulas at this element. A search through 12 December 2026 UTC of the report, related papers, public repositories and indexes found no earlier resolution. The search was incomplete, including a rate limit on a citation index.

## Verification

[`lean/BettiAnswer.lean`](../../lean/BettiAnswer.lean) proves `BettiGap.counterexample`, including the numerical semigroup and minimal generators, the Betti condition, both exact thresholds for every nonnegative real parameter, their equality criterion and the two infinity values. [The graph proof](../../lean/BettiGraph.lean) uses the least connecting threshold. Its equivalence to descending deletion and the page 56 alternative are explained in the written proof.

The [pinned setup](../../lean/README.md) checks 42 named declarations in four modules using Lean 4.35.0 with `propext`, `Classical.choice` and `Quot.sound` as the only allowed axioms. From the repository root run

```sh
python3 -B results/betti-catenary/verify.py
cd lean
lake exe cache get
lake env python3 -B check.py BettiAnswer
```

The Python checker enumerates the fiber and every possible deletion order consistent with descending weights at $p=0,1/2,1,2,\infty$. It also checks the alternative infinity convention. It uses integer arithmetic and certified comparisons of square roots.

AI systems found the example, proved the formulas, formalized the result and independently checked the argument.
