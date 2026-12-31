# Conjugacy-closed subsemigroups of Rees zero-matrix semigroups

[Catalogue](../../README.md) · [Proof](PROOF.md) · [Path criterion](PATHS.md) · [Invariant orders](ORDERS.md)

**🟡 Partial Lean · Unrefereed · 31 December 2026 UTC**

[Araújo et al., Problem 7.19](https://arxiv.org/pdf/2301.04252v3#page=52)
asks for classifications of normal subsemigroups in different families.
This answer treats Rees zero-matrix semigroups. The numbering is
from [version 3](https://arxiv.org/abs/2301.04252). The paper appeared
in the [Journal of Algebra 705 (2026), 276–353](https://doi.org/10.1016/j.jalgebra.2026.04.053).
Here a subsemigroup is a nonempty subset closed under multiplication,
and normality is closure under a relation on the **ambient**
semigroup. In particular factors in a primary step can be arbitrary
ambient elements.

Let $S=M^0(G;I,\Lambda;P)$. Its nonzero elements are triples
$(i,a,\lambda)$. A triple is supported when $p_{\lambda i}\ne0$.
A hole is a zero entry. Call a hole internal if its row and column
each contain a nonzero entry.

## Results

- [Primary, shift, trace and Otto](PROOF.md). Over any group, a
  single internal hole forces every primary-normal subsemigroup
  meeting the support to be the whole semigroup. The nilpotents
  give the only possible proper answer, exactly when the row
  neighborhoods are linearly ordered by inclusion. The other
  matrices have a rectangle test.
- [Natural, zero-avoiding and linear](COMPONENTS.md). For finite
  regular matrices over torsion groups, natural and zero-avoiding
  normality have two disjoint parametrizations. Below the support
  one uses labelled acyclic graphs. Meeting the support instead
  gives a normal subgroup and subsets of its quotient indexed by
  pairs of connected components. Linear normality over all fields
  has a shorter list for finite semigroups.
- [Prescribed labels](PATHS.md) and [inactive indices](INACTIVE.md).
  The extension theorem works over any group. Simple cycles test
  feasibility. Simple paths with one extra factor give the least
  extension containing zero. The construction includes infinite
  matrices and empty rows or columns. Finite matrices with
  inactive indices have explicit margin and corner data.
- [Invariant orders](ORDERS.md). For a finite regular matrix, a
  naturally normal subsemigroup can meet the support and still
  avoid every nonzero idempotent exactly when a bi-invariant strict
  partial order places one element above the identity and all
  conjugates of the normalized entries and their inverses. For a
  finitely generated amenable group, the test succeeds for every
  finite regular matrix exactly when the group has infinite
  abelianization. A solvable example of derived length three
  distinguishes the uniform bound from the single-element test.

For matrix units of degree at least two, the primary list has one
member and the linear list has three. The natural list consists
of strict partial orders and preorders on the labels, as two
disjoint families.

## Earlier work

[Konieczny](https://doi.org/10.1007/s00233-023-10383-w) treats finite
transformation semigroups. For Rees matrices we use the elementwise
conjugacy tests of [Araújo et al., Theorem 2.19](https://arxiv.org/pdf/2301.04252v3#page=11)
and [Mesyan, §6](https://arxiv.org/pdf/2503.02148#page=12)
([journal version](https://doi.org/10.1007/s00233-025-10532-3)).

[Graham, pp. 328–335](https://doi.org/10.1007/BF01703263) already uses
labelled paths to describe closure, characterizes nilpotence by
acyclicity and gives the finite criterion involving nested
neighborhoods. His work also supplies the normalization by connected
components. [Houghton and Sullivan](https://doi.org/10.1017/S0017089500005577)
use alternating paths to test generation by nilpotents. Here the extra
condition is that a union of ambient conjugacy classes be closed
under multiplication. It gives the internal-hole dichotomy and the
extension test for prescribed labels.

## Verification

[ReesNormal](../../lean/ReesNormal.lean) proves the internal-hole
classification and [ReesCorner](../../lean/ReesCorner.lean) the
remaining primary cases. [ReesTransfer](../../lean/ReesTransfer.lean)
proves the natural and zero-avoiding class test.
[ReesFiber](../../lean/ReesFiber.lean) and
[ReesProfile](../../lean/ReesProfile.lean) prove the supported
classification given a normalized component chart.
[ReesSeeds](../../lean/ReesSeeds.lean) gives a unique seed
description when no supported cell is used. The existence of the
normalized chart, the extensions to inactive indices, linear
normality, the simple-path construction and the order results
are proved in the text.

Two independent finite checks use Python 3.10 or later.

- [verify.py](verify.py) computes equivalence closures
  directly from product tables and witness equations. It tests
  primary normality for 597 matrices, equality of natural and
  zero-avoiding classes on those matrices and the full natural
  lists for the 325 regular matrices among them. It tests
  nilpotence indices for nested row neighborhoods.
- [verify_paths.py](verify_paths.py) compares the simple-cycle
  criterion and both path formulas with direct multiplication.
  It checks 4,868 finite-group inputs and 3,213 systems of rays
  over the additive integers. For the rays, set products and unions
  use exact arithmetic on their lower endpoints.

Run `python3 -IB verify.py` and `python3 -IB verify_paths.py` from this directory. Neither
calculation purports to decide arbitrary subset products in groups.

From the repository's `lean` directory, run
`lake env python3 check.py ReesCorner ReesProfile ReesSeeds`.
These three imports bring in all six modules.
