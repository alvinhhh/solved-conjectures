# Primary conjugacy in inverse semigroups

[Catalogue](../../README.md) · [Proof](PROOF.md) · [Square test](SQUARE.md) · [Actions](ACTION.md) · [Lean scope](FORMAL.md)

**🟡 Partial Lean · Unrefereed · 31 December 2026 UTC**

[Problem 6.3 of Araújo, Kinyon, Konieczny and Malheiro, *Four Notions of Conjugacy for Abstract Semigroups*, arXiv v2, p. 32](https://arxiv.org/pdf/1503.00915v2#page=32) asks for further classes with transitive primary conjugacy, specifically for a description among inverse and E-unitary inverse semigroups, and ultimately for a classification among all semigroups.

Write $a\,P b$ for one factor swap $a=uv,\ b=vu$ with $u,v\in S^1$, and $P^*$ for reachability by finitely many swaps. We give necessary and sufficient algebraic criteria for the inverse and E-unitary cases, together with positive classes and counterexamples. The general classification for arbitrary semigroups is outside these results.

## Results

* [Powers and restrictions](PROOF.md). For any inverse semigroup, $P^*$ is exactly shift equivalence. A single intertwiner covering the range and domain of the two corresponding powers suffices. A certificate at exponent $m$ gives a path of at most $4m-2$ steps. Transitivity of $P$ separates into two independent requirements, reducing to first powers and completing a pair of one-sided restrictions. Compatible joins with distributivity give the second automatically.
* [Idempotent intervals](INTERVAL.md). When domain and range are always comparable, transitivity amounts to moving invariant restrictions into a first interval. It holds for every inverse semigroup with linearly ordered idempotents. Comparability within each idempotent $\mathcal D$-class alone fails, even in an E-unitary monoid of translations on two rays.
* [Ordered group actions](ACTION.md). On a McAlister triple, reachability amounts to two finite orbit-meet inequalities. Transitivity asks precisely when these force two simultaneous meet equations, allowing a change of conjugating group element. For an action on a distributive lattice with finite cyclic orbits, transitivity holds exactly when every square acts trivially. This last equivalence holds for induced actions on power sets of arbitrary permutation sets, even with infinite orbits.

The criteria apply to infinite examples. They do not give a decision algorithm for an arbitrary presentation. For reachability of a specific pair the exponent is unbounded. Consider a partial chain $a$ on $m$ vertices and the empty map. If $ax=0$ and $r(a^i)\le r(x)$, then $a^{i+1}=0$, so $i\ge m-1$.

For transitivity on the whole inverse semigroup [the square test](SQUARE.md) reduces the power criterion to exponents one and two, and the McAlister implication to $m=2$. The restriction requirement remains. [Interpolation of principal ideals](REGULAR.md) extends the closure theorem to a class of regular semigroups.

## Relation to earlier results

[Kim and Roush, Definition 1 and Propositions 2 and 5](https://dml.cz/bitstream/handle/10338.dmlcz/129517/MathSlov_44-1994-3_6.pdf) give the shift and strong shift terminology and compare the relations under additional hypotheses. Their Proposition 5 assumes regularity, an order condition on left ideals and a descending chain condition on right ideals. The reverse implication from a single intertwiner here uses commuting idempotents and finite trimming.

The case of two group-bound elements in a regular semigroup already follows from the literature. Combine [Araújo et al., Proposition 3.1 and Theorem 3.2](https://arxiv.org/pdf/2301.04252v3), [Four Notions, Theorem 4.5](https://arxiv.org/pdf/1503.00915v2#page=14) and [Kudryavtseva, Corollary 6](https://arxiv.org/pdf/math/0605698#page=7). In particular this covers all finite inverse semigroups for the **closure** comparison. It does not force one swap to suffice. See also [Mesyan, Definitions 1–2 and §7](https://arxiv.org/pdf/2503.02148), where the elementary relation is denoted by a superscript $1$ and the unadorned primary relation is its closure.

[Liu and Wang, Lemma 2.3, Theorem 3.1 and Remark 3.2](https://www.degruyterbrill.com/document/doi/10.1515/math-2022-0523/html) prove transitivity for specified Bruck–Reilly extensions and for regular $\omega$-semigroups and ask for a simpler proof of the latter. The interval descent gives a direct proof for arbitrary idempotent chains, without a structure theorem for regular $\omega$-semigroups. The E-unitary counterexample in [Four Notions, §4](https://arxiv.org/pdf/1503.00915v2#page=20) already shows that E-unitarity alone cannot suffice. The two-ray example also has comparable domain and range for every element.

## Verification

[Lean](../../lean/InverseConjugacy.lean) proves the equivalence of primary closure with shift equivalence, the bound of $4m-2$ swaps and the transitivity criterion using the square and restriction tests. It also proves that distributive compatible joins suffice for the restriction test. The [formal scope](FORMAL.md) gives the precise inverse identities used. The examples, idempotent intervals, ordered actions and extension to regular semigroups have written proofs.

After [setting up Lean](../../lean/README.md), run `(cd lean && lake env python3 -B check.py InverseConjugacy)` from the repository root.

### Finite comparisons

Run [verify.py](verify.py) with Python 3. It constructs the swap graph directly, computes distances by breadth-first search and compares both relations with the support and restriction tests. The examples are the symmetric inverse monoid on three points, the two-index matrix units with zero, and power-set actions by $C_2,C_3,S_3,V_4$. For the latter four it also compares both meet tests. All 8,221 ordered pairs are checked. These finite tests illustrate the written proofs.
