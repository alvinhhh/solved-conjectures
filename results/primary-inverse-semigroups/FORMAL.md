# Formal scope

[The Lean file](../../lean/InverseConjugacy.lean) uses only `Init`.

## Setting

`PrimaryInverse.InverseMonoid` uses associative multiplication, a two-sided unit, a specified inverse satisfying both regularity equations and product reversal, and commutation of idempotents. The inverse identities are hypotheses of the equational presentation. No primary-conjugacy or shift-equivalence result is assumed.

`Ideal` is a predicate on the ambient monoid with left and right absorption. In the bridge, take the monoid to be S¹ and the ideal to be S. For an existing monoid the full predicate suffices. For a semigroup without an identity, `Adjoin` constructs a fresh unit, extends the inverse and makes the original elements an ideal. `Adjoin.primary_closure` specializes both equivalences to those vertices.

`Step` requires membership of both products and permits arbitrary ambient factors. `Walk` records exact lengths by empty walks at vertices, single swaps and concatenation. `Closure` requires a positive length. The auxiliary `Lag` and `H` accept arbitrary natural indices. Both `Shift` and `Certificate` use positive indices, written as n + 1.

## Correspondence with [the main proof](PROOF.md)

- `walk_lag`, `lag_compose` and `lag_support` give the forward implications. `lag_inside` puts both witnesses in S at lag m + 2.
- `trim_range` and `trim_domain` each use 2n swaps. `bridge_step` joins the restrictions, with one further swap on the domain side. `certificate_walk` retains stationary swaps for a length of 4m − 2 at m = n + 1. No minimality is claimed.
- `closure_iff_shift` and `closure_iff_certificate` state the main equivalences. `support_succ` preserves the same intertwiner at the next index.
- `step_iff_completion` uses the simultaneous restriction image `Joint`. `transitive_iff_tests` separates the power and restriction tests, allowing a different witness for each existence statement.
- `DistributiveJoins` specifies least upper bounds in the right-restriction order for compatible pairs and preservation by multiplication on both sides. `completable_of_joins` and `restriction_test_of_joins` give the automatic restriction test.

## Limits

The two concrete independence examples and the partial-bijection model of compatible joins are outside this file. It does not derive the inverse identities from a unique-inverse definition or prove a separate comparison between adjoining a redundant fresh unit and using an existing unit.

## First and second powers

The last section covers the inverse-semigroup power test in [the square test](SQUARE.md) using the ambient monoid and ideal of `PrimaryInverse`. The relation at index m means that some x satisfies `H a b m x`.

- `h_compose` multiplies witnesses in path order and adds their indices. The proof factors the two supported powers through the intertwiner on opposite sides.
- `power_test_iff_square_test` reduces the full power test to the implication from index two to index one. Induction on walks uses this implication at each concatenation and needs no restriction hypothesis. The witness may change.
- `transitive_iff_square_tests` characterizes transitivity by `SquareTest` and the original `RestrictionTest` at index one.

The bound concerns a test over all vertex pairs. Reachability for a specified pair still uses an arbitrary positive index. The McAlister triple and general regular-semigroup sections are outside this file.
