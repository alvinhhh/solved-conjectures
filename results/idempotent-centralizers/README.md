# Conjugacy in the centralizer of an idempotent

[Catalogue](../../README.md) · [Proof](PROOF.md) · [Exact length](LENGTH.md) · [One swap](PRIMARY.md) · [Lean scope](FORMAL.md)

**🟡 Partial Lean · Unrefereed · 31 December 2026 UTC**

Fix a nonempty set $X$ and a transformation $e$ with $e^2=e$. Work in $C(e)=\{a:X\to X:ae=ea\}$ with maps acting on the right. Its roots are the points of $R=Xe$. A map in $C(e)$ sends each fibre into the fibre of the image of its root. We use choice for arbitrary sets. The number of nonroots available at $r$ is $k_r=|e^{-1}(r)\setminus\{r\}|$.

[Araújo, Konieczny and Malheiro, Problem 8.3, p. 39](https://arxiv.org/pdf/1301.1568v3#page=39) ask for c-conjugacy and class counts in further transformation semigroups. [Araújo, Kinyon, Konieczny and Malheiro, Problem 6.5, p. 32](https://arxiv.org/pdf/1503.00915v2#page=32) also ask about primary and trace conjugacy. Both specifically name the centralizers considered here. We treat this family at every cardinality. The questions also invite work on other families.

Two maps in $C(e)$ are connected by a chain of factor swaps exactly when they are shift equivalent in $C(e)$. The intermediate maps can all commute with the same idempotent, even when $X$ is infinite. Prescribing the length and the two composites makes the problem stricter. At each stage, every fibre must have room for the distinct endpoint pairs assigned to it.

## What to compare

| Relation | Test and count |
| --- | --- |
| c-conjugacy | [Root restriction](ROOTS.md) suffices for at least two roots. With one root use the partial-map test after deleting that root. |
| One primary step | [Two image sets with roots adjoined](PRIMARY.md) and capacity inequalities for the missing values. In the finite case one can also count the ordered pairs of witnesses. |
| Primary neighbourhoods | [Rows of the one-step relation](ROWS.md) give a finite enumeration. On any infinite $X$ there are $2^{|X|}$ distinct rows, already among elements of a single c-class. |
| Transitive closure of primary conjugacy | [Shift equivalence](PROOF.md) on all elements. On an infinite set there are again $2^{|X|}$ classes. On a finite set use the trace count. |
| Trace conjugacy on group-bound elements | [Stable permutation systems](TRACE.md) give cycle data with a capacity constraint, a finite coefficient formula and a cardinal formula for arbitrary infinite fibres. |

The one-step relation can fail transitivity. Its neighbourhoods need not partition the monoid. The distinction between rows and connected components matters even for small sets. Every element is group-bound on finite $X$. On infinite $X$ the trace count concerns only that domain.

## Keeping the same idempotent at every step

Suppose $a,b,g,h\in C(e)$ satisfy
$$
                  ag=gb,\quad bh=ha,\quad gh=a^m,\quad hg=b^m,\quad m\ge 1.
$$
A sequence of $m$ swaps with forward and reverse composites $g,h$ implies these equations. The converse with these same composites and length is subject to a further constraint. [Exact length](LENGTH.md) reduces it to a sequence on the roots alone and a count of distinct pairs of endpoints in each intermediate fibre.

For example, take [the seven-point array](https://github.com/alvinhhh/solved-conjectures/blob/main/results/transformation-lags/LAG.md#a-fixed-pair-that-needs-extra-points) as a fibre with root $0$. Add a second fibre of size three on which all four maps are constant to its own root. At lag two there are ten different pairs of endpoints at the middle stage, so there is enough space in the unrestricted ten-point monoid. But nine of those pairs must be in the same fibre. Indeed the first root arrows are inverse permutations since the starting root map is the identity on two roots. The second arrows must return each root along the same route since both composites fix both roots. Neither fibre has nine points. Different composites work by passing through $e$.

For existence with a possibly longer sequence, write $N$ for the size of the first finite set in the decreasing family $\{r:k_r\ge q\}$ indexed by cardinals $q$ starting at zero. A [construction using the large fibres](PROOF.md) gives a sequence of $3m+2N-2$ swaps *inside the fixed monoid*. It works even when the capacities have no maximum. The bound need not be optimal.

## Relation to earlier work

* [Araújo and Konieczny (2003)](https://doi.org/10.1016/S0021-8693%2803%2900499-X) give the fibre description and the partial transformation model in rank one. Their [2004 paper](https://doi.org/10.1081/AGB-120029913) studies Green's relations and extensions respecting the cross-section. The c-test for two or more roots is a short restriction and lifting argument. The counts use the [finite partition formulas](https://github.com/alvinhhh/solved-conjectures/blob/main/results/primitive-partitions/CLASSES.md) and the [infinite component counts](https://github.com/alvinhhh/solved-conjectures/blob/main/results/infinite-transformation-classes/PROOF.md).
* The stable trace criterion also follows from the [group-part reduction in Theorem 4.5](https://arxiv.org/pdf/1503.00915v2#page=14) and the earlier [natural-conjugacy theorems, in particular Theorem 4.23 of v2](https://arxiv.org/pdf/2301.04252v2#page=25), applied to the group parts. We give the direct proof to obtain the counting data.
* [Kim and Roush (1994), Propositions 2 and 5](https://dml.cz/dmlcz/129517) study shift and strong shift equivalence in a fixed semigroup. Their reductions and positive result under regularity and ideal conditions do not assume arbitrary intermediate sets. Here the construction works without those regularity or chain hypotheses. It refines [ordinary interpolation](https://github.com/alvinhhh/solved-conjectures/blob/main/results/transformation-lags/LAG.md) by tracking where each root and each pair over it can fit.

* For ordinary finite maps see [Hernández-Corbato, Le Calvez and Ruiz del Portal, Proposition 2.3](https://msp.org/gt/2013/17-5/gt-v17-n5-p11-p.pdf#page=8) on shift equivalence and the eventual permutation. The eventual-image formulation in [Leinster, Proposition 3.2](https://arxiv.org/pdf/2210.00302v1#page=10) places the stable-system witnesses in a categorical setting. The finite first-return types use the classical [wreath-product cycle data](https://link.springer.com/article/10.1007/s10801-019-00934-2). Here the different types must fit simultaneously into the available fibres.

## Verification

[Lean](../../lean/IdempotentCentralizers.lean) proves the construction in the [exact-length test](LENGTH.md). Given the ladder on the roots and the capacity inequalities, it builds the required maps on $X$ and proves that their composites are the prescribed ones. The [formal statement](FORMAL.md) describes the input data. The necessity of these conditions, the unrestricted shift theorem, the one-step criteria and the counts have written proofs.

After [setting up Lean](../../lean/README.md), run `(cd lean && lake env python3 -B check.py IdempotentCentralizers)` from the repository root.

### Finite checks

In this directory run `python3 -IB verify.py` and `python3 -IB verify_paths.py`. Both use only the standard library.

* [verify.py](verify.py) compares direct pair counts with the extension formula on all 11 idempotent types on one to four points. The comparison covers 72,451 ordered pairs of maps using 1,489 pairs of unit-orbit representatives for the formula. It also checks neighbourhood counts, primary components against stable signatures, the trace coefficient formula, c-class counts, and the six-point obstruction in the one-step proof.
* [verify_paths.py](verify_paths.py) compares the exact-length test with direct composition of factor pairs at lags one through three on seven specified idempotents. Of 3,098 lag tuples, 3,066 are realizable at the given length and 32 fail. It also checks the ten-point example.

The scripts test the stated finite instances. The orbit-stabilizer weight formula, infinite cardinal arguments and general constructions have separate written proofs.
