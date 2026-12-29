# The colouring game with singletons, triples and larger parts

[Catalogue](../../README.md) · [Proof](PROOF.md) · [Lean theorems](../../lean/PoolTripleAnswer.lean) · [Finite checks](verify.py)

**✅ Fully Lean verified · Unrefereed · 29 December 2026 UTC**

[Jayasinghe, Open problem 5.1](https://arxiv.org/pdf/2610.12508v1#page=7) asks for an exact formula when triples are allowed alongside singletons and larger parts. Alice starts and tries to complete a proper colouring from a fixed palette. Bob tries to prevent completion.

Let $A\ge1$ be the number of singletons. List the remaining sizes $s_1\ge\cdots\ge s_n=3$, with $D$ of them at least four. Set $R_j=\sum_{i=1}^j s_i$, with $R_0=0$. If $\omega$ of the listed sizes are odd, set $\delta=2$ for $A<\omega$, $\delta=1$ for $A=\omega$ or $\omega+1$, and $\delta=0$ otherwise. Write $P=A+\sum_i\lceil s_i/2\rceil$.

For $n\ge2$ the answer is

$$
\chi_g=\min\left\{P-\delta,\quad
  \min_{0\le j\le\max(0,D-1)}
  \left(2(A+n-j)-3+\left\lceil\frac{\max(0,R_j-A+1)}2\right\rceil\right)\right\}.
$$

For $n=1$ the answer is $P-\delta$. The triple assumption matters. For graphs without triples the range of prefixes can change. The [proof](PROOF.md) identifies the previously known cases and gives both players' strategies. Once the parts are sorted, the expression takes a single pass to evaluate.

## Verification

[`TripleGame.palette_threshold`](../../lean/PoolTripleAnswer.lean) proves both directions for every palette size. The input is a finite graph given by its partition into independent parts, with edges between every two different parts. Alice moves first. The predicate `Win` means that **Bob** can force a blocked vertex, so the theorem says precisely that Bob wins if and only if the palette is smaller than the [formula](../../lean/TripleFormula.lean). Both players may choose any legal move.

The theorem assumes at least one singleton, at least one triple and no pairs. It includes the single-triple case. The results quoted in the proof for graphs without singletons or without triples are outside this theorem.

The [formal proof](PROOF.md#how-the-lean-proof-works) uses a different count for the lower bound. The Python checks compare the formula with unrestricted numerical minimax on 3,150 graphs and test 400 fixed-palette games.

From the repository root, with the [pinned Lean setup](../../lean/README.md), run

```sh
(cd lean && lake env python3 -B check.py PoolTripleAnswer)
python3 -IB results/triple-parts/verify.py
python3 -IBO results/triple-parts/verify.py
```
