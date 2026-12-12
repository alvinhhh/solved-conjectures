# Shapley–Shubik power with unequal small voters

[Catalogue](../../README.md) · [Proof](PROOF.md) · [Lean theorem](../../lean/ScaleReal.lean)

**✅ Fully Lean verified · Unrefereed · 11 December 2026**

Fix a positive real number $s$. In a finite weighted voting game, small voters have weights in $[s,2s)$ and big voters have weights at least $2s$. Let $S$ and $B$ be their respective total weights. For every real quota $0<T\le S+B$, the probability that a big voter is pivotal in a uniformly random order satisfies

$$
\Phi\le\frac{2B}{S+B}.
$$

The factor two is sharp for each $s$. One voter of weight $ks$ and $k-1$ voters of weight $s$ at quota $ks$ give a power-to-proportion ratio of $2-1/k$ for every integer $k\ge2$.

Gafni, Lavi and Tennenholtz describe the model in [footnote 1](https://jair.org/index.php/jair/article/download/13136/26720#page=5) and test the proposed extension of Theorem 3.1 in [Section 7](https://jair.org/index.php/jair/article/download/13136/26720#page=18). The proposal is unnumbered. Priority remains unconfirmed.

The proof counts the insertion slots where a given voter would be pivotal. It also gives a second proof using subsets, the approach used for the integer theorem `VoteScale.unequal_units`. For the real theorem `VoteScale.real_unequal_units`, round the scaled weights and quota upward. A sufficiently large scale preserves every coalition outcome, even at a tie.

## Source and checks

The [journal paper](https://doi.org/10.1613/jair.1.13136) and [preprint](https://arxiv.org/pdf/2108.09216#page=19) discuss the variable-weight model. A search of subsequent citations, indexed papers, public repositories and the [reference catalogue](https://github.com/1337isnot1337/solved-conjectures/tree/080f6dbb8651f7b48dcdc600b2a7ac0d657a94d5) on 11 December 2026 (Pacific time) located no earlier proof of this extension. Some database searches timed out.

The [independent check](verify.py) compares 369,888 labelled orders on 928 weight profiles with exact subset counts. It tests 220,140 quota and group choices, 216,384 local inequalities and 55 sharpness cases.

## Reproduction

The nine local Lean modules passed a clean build and kernel replay with Lean 4.35.0. All 21 named declarations use at most propositional extensionality, classical choice and quotient soundness. The integer proof includes the case of equal weights at the dividing line in the stronger theorem `VoteScale.ordered_weights`.

From the repository root, with the [pinned Lean dependencies](../../lean/README.md) installed, run

    (cd lean && lake env python3 -B check.py ScaleReal)
    python3 -B results/unequal-small-voters/verify.py

AI systems developed and formalized the proof, reconstructed the question and checked the argument independently.
