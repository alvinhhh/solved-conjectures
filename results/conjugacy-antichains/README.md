# Incomparable formulas for semigroup conjugacy

**Priority correction · 31 December 2026.** The existence question had already been answered. [Haobo Ma and Wenlin Zhang’s construction](https://github.com/the-omega-institute/trureturing/issues/29430#issuecomment-6936627991), described publicly on 17 November, uses the size of the semigroup to choose between natural and Otto conjugacy. [A second construction](https://github.com/QingCaiA/semigroup-conjugacy-thresholds/blob/f0393e2e289014ef85221912cd5393eeec25668c/Conjugacy/Antichain.lean#L88-L96), dated 12 December, counts left zeros. We withdraw any claim to the first solution or first formalization of Problem 7.16 and the antichain part of Problem 6.21. This entry is excluded from the original count. The argument below uses power equations and gives a divisibility criterion for inclusion.

[Catalogue](../../README.md) · [Proof](PROOF.md) · [Formal statement](../../lean/PowerSyntax.lean)

**✅ Fully Lean verified · Unrefereed · 29 December 2026 UTC**

[Problem 7.16](https://arxiv.org/pdf/2301.04252v3#page=52) asks for
an infinite antichain of notions of conjugacy. A notion must give
an equivalence relation on each semigroup and ordinary conjugacy on
groups. Compare two notions by inclusion on all semigroups.

**An explicit answer.** For a prime $p$, relate equal elements and
also any two elements $x,y$ satisfying
$$
 xg=gy,\quad yh=hx,\quad x^p u=u y^p,\quad
 y^p v=v x^p,\quad vx^p u=y^p,\quad uy^p v=x^p
$$
for some $g,h,u,v$ in the semigroup. Each such relation is an
equivalence, since the witness pairs compose. In the cyclic group of
order $p$ with zero adjoined, a generator and the identity are related
for $p$ and for no other prime. The relations are therefore pairwise
incomparable even on finite inverse monoids with zero.

The [proof](PROOF.md) gives an exact test for inclusion between
formulas indexed by arbitrary finite sets of exponents. It uses
a finite metabelian group with zero to separate each failed
implication. Every strict interval in this family contains an
order-isomorphic copy of every countable partial order.

## Verification

The file [PowerSyntax](../../lean/PowerSyntax.lean) proves
`PowerRelation.antichain` in Mathlib's first-order logic with a
single binary operation. It exhibits a sequence of formulas with
two free variables. Each defines an equivalence on every semigroup,
agrees with `IsConj` on every group, and implies another member on all
semigroups exactly when the indices agree.

[PowerConcept](../../lean/PowerConcept.lean) proves the semantic
properties of the power tests and constructs their formulas.
[PowerSpectrum](../../lean/PowerSpectrum.lean) proves the
divisibility criterion and the separating examples. Index $a$ in
a formal set of exponents denotes $a+1$. The interval construction
and the two-case lower bound in §§3–4 of the proof can be read
independently of the formal answer to Problem 7.16.

From the repository root, check all three modules with the [pinned Lean project](../../lean/README.md).

```sh
(cd lean && lake env python3 -B check.py PowerSyntax)
```

From this result directory, run `python3 -IB verify.py` with Python 3.10 or newer. The
[checker](verify.py) tests all labelled semigroups of orders one
through three, the divisibility spectra in selected finite groups,
and the interval construction on all four-element preorders. It
also checks finite product obstructions for sets of exponents from
1 through 6. These last tests explore the cost of describing
the relations by existential conjunctions of equations.

## Related work

The question goes back to [Araújo, Kinyon, Konieczny and Malheiro,
the antichain part of Problem 6.21](https://arxiv.org/pdf/1503.00915v2#page=34).
[Jack, §7](https://arxiv.org/pdf/2411.16284v1) gives a chain in
the inverse semigroup setting. The universality of finite sets under
divisibility domination is due to [Fiala, Hubička and Long, Theorem
2.1](https://arxiv.org/pdf/1402.3736#page=3). We use divisibility as
an inclusion test for conjugacies and give an explicit construction
with both endpoints excluded. These statements refer to the linked
preprint versions.
