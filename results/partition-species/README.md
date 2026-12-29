# Natural conjugacy in three diagram monoids

[Catalogue](../../README.md) · [Proof](PROOF.md) · [Lean counting formulas](../../lean/SpeciesQuotient.lean) · [Three-label counterexample](../../lean/SpeciesCorrection.lean)

**✅ Fully Lean verified · Unrefereed · 29 December 2026 UTC**

[Problem 7.7 of Araújo et al.](https://arxiv.org/pdf/2301.04252v3#page=51)
asks for a species whose unlabelled types count natural conjugacy classes
of the finite partition monoid. Use **bipartite incidence graphs** with
the indices as edge labels. A partial matching between the two vertex
sets records transversal blocks. A condition on exposed vertices picks
out exactly the normal forms of Definition 5.3.

The [proof](PROOF.md) gives the species, a polynomial test, two finite
counts and a derivation from the four conjugacy equations. One count
uses simultaneous row and column permutations of binary matrices of
order $2n$ with exactly $n$ ones. Each matrix can be tested without
constructing any conjugacy witnesses.

For partial Brauer diagrams the choice of witnesses changes the answer.
On three labels, an upper hook at $1,2$ and a single string from $3$ to
$1'$ give a class of six diagrams. No member satisfies Definition 5.12.
In the full partition monoid that hook can be erased. This disproves
the restriction assertion before Definition 5.12 and the existence
clause of Theorem 5.13 in [the cited preprint](https://arxiv.org/pdf/2301.04252v3#page=37).
The [paired case](BRAUER.md) gives a corrected classification,
a formula for the number of internal classes identified by inclusion,
and the growth of its maximum. For the ordinary Brauer monoid, the
normal forms agree with Definition 5.15.

| Natural classes | $n=0$ | $1$ | $2$ | $3$ | $4$ |
| --- | ---: | ---: | ---: | ---: | ---: |
| Partition | 1 | 2 | 5 | 14 | 52 |
| Partial Brauer | 1 | 2 | 5 | 12 | 30 |
| Brauer | 1 | 1 | 3 | 4 | 9 |

The [port series](PORTS.md) counts both paired families by size and
rank and gives asymptotic estimates. For the full partition monoid,
put $r=W(2n)$, so $re^r=2n$. The [number of classes](GROWTH.md) is
asymptotic to $B_{2n}\exp(-r^2/8-r)/n!$, with $B_j$ the Bell numbers.
[Block and rank fluctuations](DISTRIBUTION.md) describe a uniformly
chosen class.

These counts address the natural-conjugacy cases of Problem 7.8 for
the three indicated families. Its other relations and monoids remain
outside this result. The numbering and correction refer specifically
to arXiv:2301.04252v3. The [journal article](https://doi.org/10.1016/j.jalgebra.2026.04.053)
may differ.

## What is counted

The answer to Problem 7.7 gives every coefficient of the isomorphism-type series. It also addresses [Problem 7.8](https://arxiv.org/pdf/2301.04252v3#page=51) for natural conjugacy in the three monoids above. The other relations and monoids in that question remain outside the scope of this result. All references to the disputed statements use version 3 of the preprint.

## Formal statements and scope

The Lean namespace is `NormalDiagram`. The underlying multiplication
is relation composition on Boolean colours of the rows. This implements
stacking, since a choice of boundary colours extends to the middle row
precisely when it is constant on the induced blocks.

* `classEquiv` identifies the quotient by natural conjugacy with normal
  forms up to simultaneous relabeling. `natural_coefficient` counts
  orbits by averaging fixed incidence graphs over permutations of
  the $n$ edge labels. `natural_square` averages fixed square masks
  over permutations of $2n$ names.
* `pbEquiv` uses internal partial Brauer witnesses and the corrected
  reduction. `no_printed_representative` and `ambient_strict` give
  the obstruction in degree three.
* `brauerEquiv` identifies the internal ordinary Brauer classes with
  the orbits of ordinary forms.

The polynomial running time, rectangular cycle index, rank refinements,
fibre sizes and asymptotic results are proved in the accompanying text.

The [pinned Lean project](../../lean/README.md) checks the three branches together. Run this from the repository root.

```sh
(cd lean && lake env python3 -B check.py SpeciesQuotient SpeciesCorrection SpeciesRestore)
```

## Finite checks

Run `python3 -B verify.py` and `python3 -B ports.py` from this directory.
Both use the Python standard library. The first checks direct conjugacy
and the square formula through degree three, and the incidence and
normal form tests through degree four. The second compares three exact
rank enumerations for each paired family through degree twenty.
