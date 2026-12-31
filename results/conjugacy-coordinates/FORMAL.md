# Conjugacy coordinates

[The Lean proof](../../lean/ConjugacyCoordinates.lean) treats the full Cartesian question for c-conjugacy and primary closure in [the classification](RECTANGLES.md). It uses the multiplication and left-annihilator definitions in [the separation tests](PROOF.md). No finiteness, identity, decidable equality or choice of zero is required. The statements also extend to an empty carrier where their hypotheses allow it.

* `C` uses two intertwiners in the unitization. `SameAnn` tests every left multiplier for each two-sided zero, so the test is vacuous without zero. `Option S` adds a fresh identity. An existing identity acts identically, so a duplicate has no effect on witnesses or annihilator equality.
* `Primary` records finite paths of swaps, with reflexivity accounting for the identity swaps. `c_equivalence` and `primary_equivalence` establish both equivalences. `Full` means separation and existence of all intersections. `full_iff_unique` proves the equivalent unique-intersection statement for every pair of representatives.
* `full_without_zero` proves the equivalence with commutativity and a common right multiplier for each pair. `primary_le_c_without_zero` proves the containment forcing primary classes to be singletons under separation.
* `full_with_zero` proves the equivalence with every element being primary-connected to zero. This is the component formulation of the primary row with zero. `nil_of_primary_zero` proves elementwise nilpotence by rotating powers along a path. `powPos a n` means the power with exponent n + 1. `c_eq_of_nil` proves c-conjugacy is equality in any nil semigroup. `full_forces_one_column` applies to any second relation and shows that each representative is related to zero.

The algebraic translation to a contracted commutator quotient, trace conjugacy, the general separation tests, finite refinements and fibre product examples are outside this file. No quotient multiplication is constructed.
