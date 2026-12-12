# The sharp leading coefficient for distinct rational powers

[Catalogue](../../README.md) · [Proof](PROOF.md) · [Binary construction](lower.md) · [Upper bound](upper.md) · [Periodic classes](BALANCE.md) · [Rank and disappearance](CIRCUITS.md) · [Lean estimates and limit](../../lean/WheelResult.lean) · [Exact checks](verify.py)

**✅ Fully Lean verified · Unrefereed · 12 December 2026 UTC**

Lean proves both estimates at every length and the exact limiting coefficient. For $n\ge1$, the maximum differs from $(1+\sqrt5)n^2/28$ by at most $n$, uniformly over alphabets of at least two letters.

## Problem and result

A rational power consists of at least two copies of a nonempty block followed by a possibly empty proper prefix of the block. Count the different such strings that occur contiguously in a word of length $n$. Each string counts once, however often it occurs and however many periods it has. Let $\mathrm{RP}(n)$ be the largest possible count over all alphabets, and $\mathrm{RP}_q(n)$ the largest over words on a fixed alphabet of $q$ letters, with unused letters allowed.

In [*On the Number of Rational Power Factors in a Finite Word*](https://arxiv.org/abs/2605.14955v1), Shuo Li and Yuan Song give a binary construction with leading coefficient $1/9$ in [§5, p. 14](https://arxiv.org/pdf/2605.14955v1#page=14) and an upper bound of $n^2/8+O(n)$ in [Theorem 10, p. 8](https://arxiv.org/pdf/2605.14955v1#page=8). In [§6, p. 15](https://arxiv.org/pdf/2605.14955v1#page=15) they report a simulation near $0.115n^2$ and suggest improving both bounds. This is an asymptotic problem raised in the conclusion. They give no numbered conjecture or proposed exact constant.

Put $\varphi=(1+\sqrt5)/2$. For every $n\ge0$ and $q\ge2$ we obtain
$$
\frac{\varphi}{14}n^2-n
\ \le\ \mathrm{RP}_2(n)
\ \le\ \mathrm{RP}_q(n)
\ \le\ \mathrm{RP}(n)
\ \le\ \frac{\varphi}{14}(n+1)^2+\frac n2.
$$
Thus the exact leading coefficient is **$\varphi/14=0.115573856339\ldots$**, even on two letters. The finite maximum and the optimal linear error remain undetermined here.

## Main ideas and prior work

The lower construction uses Fibonacci blocks. Closeness to the best final period costs only a quadratic rounding error, so the block depth can be chosen to fit every length. Li and Song's [public TeX source](https://arxiv.org/src/2605.14955v1) already contains the construction, a least-period pattern and the experimental coefficient $3025/26176$. See the excluded section of `mainthm.tex`, lines 678–911. The [lower proof](lower.md) allows variable depth and controls the error uniformly. It also derives the experimental polynomial as a lower bound.

The upper proof builds on the primitive conjugacy classes and factor graphs used in [Li and Song, Sections 3–4](https://arxiv.org/pdf/2605.14955v1#page=4). When two active cycles exhaust the available cycle count at one order, their common paths restrict which periods can appear at later orders. A sum over integer orders with an explicit quadratic correction accounts for the intervening periods and the last incomplete interval.

The [Huang–Wen count](https://arxiv.org/pdf/1811.11444#page=14) concerns specified powers in factors of the Fibonacci word. [Parshina and Puzynina, proof of Proposition 7](https://arxiv.org/pdf/2111.00863v3#page=8) also count periodic factors in a segment when studying closed words. Searches of papers, preprints, citation indexes and public solution repositories through 12 December 2026 UTC found no proof of this exact extremal coefficient. Search coverage is incomplete. No originality is claimed for the Fibonacci family, its experimental pattern or the classical graph estimates.

## Verification

[WheelResult](../../lean/WheelResult.lean) contains the final theorems in the namespace `RationalPower.Wheels`.

* `upper` proves the bound $\frac{\varphi}{14}(n+1)^2+\frac{n-C(1)}{2}$ for each word, where $C(1)$ counts its distinct letters. Only decidable equality on the alphabet is needed.
* `sharp_bounds` gives the two finite estimates above and the comparison of the three maxima. The [binary lower bound](../../lean/PowerAnswer.lean) supplies a word at every length.
* `uniform_error` bounds the absolute error by $n$ for $n\ge1$. The theorem `sharp_limit` proves convergence to $(1+\sqrt5)/28$ for any sequence of alphabets with at least two letters each. Taking the alphabet to be the natural numbers at every length covers the unrestricted maximum.

The [count](../../lean/PowerBasic.lean) is a finite set of lists in the first $n$ positions of a function on the natural numbers. Any finite word on a nonempty alphabet extends to such a function by repeating a fixed symbol. [WheelAlphabet](../../lean/WheelAlphabet.lean) proves that the maximum is attained and that recoding the symbols by their first occurrences suffices. A maximizing prefix on the natural numbers uses at most $n$ symbols, so allowing all finite alphabets gives the same maximum.

The upper bound uses the following steps.

1. [Cover the words](../../lean/WheelTable.lean) by primitive periodic classes. Rotate each class to put a missing block at the chosen phase. Keep distinct classes separate even when both numerical endpoints agree.
2. Use the [rank and disappearance inequalities](CIRCUITS.md). At a unit increase of factor complexity, [two circuits](../../lean/WheelShort.lean) constrain the periods of every other visible class, even those that are not yet active.
3. [Select the stopping order](../../lean/WheelStop.lean). Before it, [join the intervals](../../lean/WheelSchedule.lean) using the two defining periods and the [gap estimates](../../lean/WheelReserve.lean). At and after it, the [remaining lifetimes](../../lean/WheelLife.lean) give the [terminal bound](../../lean/WheelEnding.lean).
4. [WheelCertificate](../../lean/WheelCertificate.lean) thus supplies all premises of the [charge estimate](BALANCE.md) on an ordered alphabet. Recoding removes the order assumption.

The comparison with the experimental polynomial, examples of rotations and the separate convention requiring every letter to occur are supplementary written observations. The extremal estimates and limit above do not depend on them.

Lean 4.35.0 uses [pinned dependencies](../../lean/lake-manifest.json). Only `propext`, `Classical.choice` and `Quot.sound` are permitted. After [setup](../../lean/README.md), run from the Lean directory

```sh
lake env python3 -B check.py WheelResult TraceOrders
```

From this result directory run

```sh
python3 -B verify.py
python3 -B check_certificate.py
```

The first checker uses exact arithmetic. It tests all equality patterns through length 8, all binary words of lengths 9 through 12, rotations of the constructions, parameter choices through length 100,000 and finite ranges of the upper-bound inequalities. The [second checker](check_certificate.py) tests the periodic profiles and upper estimates on short words and selected longer constructions. The proofs do not depend on extrapolating these tests.
