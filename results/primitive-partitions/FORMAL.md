# PrimitiveHeight

The entry point is `PrimitiveHeight.maximum_rule` in [PrimitiveHeight.lean](../../lean/PrimitiveHeight.lean). The file imports only `Init`. It represents a primitive set by a list of positive naturals with neither direction of divisibility between any two different positions. This also excludes duplicates. `Attains N k` requires at least two parts. `Maximum N k` means actual attainment and an upper bound on every attained length.

For a finite list of row labels `ms` and a row length function `a`, put K = tally ms a, N = cost ms a + d. The theorem gives both equivalences for b ≥ 121 under the inputs below.

* K is the maximum exactly when d ≥ 12 or `Test ms a b d` holds.
* K − 1 is the maximum exactly when d ≤ 11 and that test fails.

## Inputs

* `Labels ms` requires distinct labels, each 1, 5, 7, 11 or at least 13. Divisibility of two entries m·2^u·3^v and n·2^x·3^y must imply u ≤ x, v ≤ y and either m = n or 5m ≤ n. This is the needed consequence of the arithmetic of row labels coprime to six.
* `Encoded ms N` requires every primitive list of mass at most N to be a permutation of an array of rows. The j-th entry of a row of length r is m·2^(r−1−j)·3^j times a positive integer. This is where factorization, row sorting, and completeness of the finite list of labels enter. No optimality, excess classification or maximum-length assertion is assumed.
* `Cut ms a b` and `Cut ms a next` say that each selected slot is at most the indicated cutoff and each omitted slot is at least that cutoff. The input d < next bounds the remaining budget. `AtBoundary` witnesses a last selected slot of weight b. `Boundary` requires every slot in columns 0 and 1 of weight exactly b to be selected. For the intended labels the latter follows from uniqueness at those weights, which is left as an input here.
* `Supply ms b` requires all labels m congruent to 1 or 5 modulo 6 with 4m < 5b to be present. This supplies actual rows for the exchanges. There is no assumption on the availability of a desired gain.

## Proof coverage

* `coef_formula` identifies the slot coefficients. `cheapest`, `budget_upper` and `transfer` use a balance of deficits and excesses. The window and stability estimates concern row profiles, so all selected columns in a row form an initial segment.
* `canonical_mass` and `strict_primitive` construct and check actual lists. `small_surcharge` isolates the only possible positive correction below 12. `replace_eight` proves the change from 8 to 16 on any primitive list containing 8.
* `small_iff` is the exact small-excess equivalence. Only slots in [b−11,b+11] can change, with unchanged total cardinality. The second branch counts the entire final first row. The test is a proposition on row lengths, not executable subset-sum code.
* `middle_profiles` checks explicit one- or two-exchange witnesses for 24 boundary residues and 13 gains. These establish coverage, not the full list of missing smaller gains. `large_profile` constructs one or two disjoint changes for gains 25 through b+15 using residue choices. `band_strict` proves the required row inequalities. `interval` combines the constructions from 12 through b+15.
* `drop_boundary` keeps the same separating cutoff after removing one boundary slot. This allows `fallback` to use the gain b+d directly without a separate lower bound on the previous occupied weight. For the upper endpoint it suffices to find an omitted slot within six units of b.

The file does not derive the input representation or label arithmetic from unique factorization, certify the numerical threshold 3349, handle all smaller budgets, count partitions, or prove a running-time bound. The theorem is conditional on the stated row and cutoff data.
