# What Lean proves about the finite examples

[TransLag](../../lean/TransLag.lean) checks the route and counting model in [the sharp example](SHARP.md) and [the spectrum theorem](SPECTRUM.md). All counts include the root. The file uses integers `m ≥ 2`, with labels numbered from zero in row-major order and the
first `B` labels black. It takes `D_i = 4m(i+1)` and `C = m + floor(m/2)`.

## Exact statements in the model

- `array_table`, `parameters`, `depth_spacing` and `endpoint_sizes` establish
  both parity cases, the color and balance identities, the depth gaps and
  equality of the two finite sums for the endpoint sizes.
- `same` encodes when two path addresses represent the same ancestor.
  `Routes` allows arbitrary target labels and nonnegative losses for each
  label in each direction. It requires target depth capacity, preservation
  of shared ancestors under truncated shifts, and the leaf round trips.
  `witness_routes` constructs the two shifts. For lag below the trunk length,
  `rigid_routes` forces the label assignments to be identities and the losses
  to be constant, of the form `u+r,v+s` with lag `m+r+s`. The proof uses the
  actual row and column functions and a descending induction on the finite
  labels. `minimum_route_lag` gives the least lag in this model.
- `leftStage` and `rightStage` sum the per-label maxima and the shallow
  counts from SPECTRUM. `stage_endpoints`, `peak`, `stage_bounds` and
  `fits_iff` compute their exact maximum for `0 ≤ t ≤ u`. It is
  `sizeX + max(0, W(u-t)-qu)`. The proof treats the two sides of the
  column-stem boundary separately and computes the final segment exactly.
- `critical` sums the disjoint contributions used for a lower bound in
  SHARP. `best_split` minimizes this count at fixed extra length by putting
  every extra step on the reverse arrow. `short_route_cost` applies the
  resulting obstruction to every shorter route, including the contribution
  of the isolated fixed points.
- `realizes_iff` solves the two count tests together. With `f` extra root
  leaves and `h` isolated fixed points, at `N = sizeX + f + h` the unique
  length satisfying the upper witness test and every shorter-route
  obstruction is `m + max(0, u - floor((qu+f)/W))`. The definition
  `Realizes` does not assume this formula or an upper bound on the length.
  `invert_extra` and `sharp_endpoints` give the inverse construction and
  its endpoints. `spectrum` gives the equivalence between the full integer
  interval `[m,m+floor(m/2)]` and existence of such counts `f,h` at every
  `N ≥ sizeX + u(W-q)`.

## Boundary of the claim

The path and count model is the starting point. The file does not construct
the quotient trees or prove that arbitrary transformation witnesses induce
these routes. It does not identify cardinalities of the canonical pair sets
with the two sums, prove disjointness for the lower count, or derive the
effects of extra leaves and isolated fixed points from actual maps. Those
steps remain in SHARP and SPECTRUM. Applying the interpolation theorem in
LAG, passing to pointed partial transformations, the identical-map case
`m = 1`, and the universal upper bound for unrelated inputs are outside
this file. In particular `spectrum` concerns `Realizes`, not a predicate on
transformation monoids.
