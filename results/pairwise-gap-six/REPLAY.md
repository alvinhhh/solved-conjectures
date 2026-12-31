# Soundness of one normalized leaf

[GapSixReplay.lean](../../lean/GapSixReplay.lean) treats a single cell and a fixed assignment in a linearly ordered commutative ring. Integer coefficients and multipliers are cast into that ring. The argument uses no division in the ring, so it applies in particular to ordered fields. The only division in the charge is Euclidean integer division.

## Correspondence with the six-element calculation

Use the linear forms of [§7 of the proof](PROOF.md) and the indexing of [Support.leaf](certificate_verify.py). Flatten the vertex blocks into the column list, using each live coordinate once. Omit the identically zero slot at index k for F(empty) and identify one-role deletions with the full value before collecting coefficients. Set nn to false on q coefficients and true on F values. Each column inherits d, the positive integer sum of its vertex masses before division.

* For a variable v, barycentric weight w and block coordinate x, supply d x = w v. With 0 ≤ w ≤ 1 and −610000 ≤ v ≤ 610000, `block_bounds` gives the two scaled bounds in `bounded`. The nonnegativity of x for a role value is a separate input.
* Use the support differences as equality rows and the outside directions and local constraints as nonnegative rows. Each list entry pairs the integer multiplier with a row over all columns. `checked` permits a signed multiplier when the row evaluates to zero. Otherwise both the row value and multiplier must be nonnegative. This semantic premise suffices even if an inequality happens to be tight. The file format imposes the stronger restriction that every inequality multiplier is nonnegative. The normalization row is separate and must evaluate to one.
* `residual` computes each coefficient of Q cost − margin norm − mix. The shared directions are ordinary rows here. The signed measure t and moment formulas in the compressed calculation must yield those same coefficients. The finite sum identities and `decompose` derive the evaluated identity from the coefficient formula.
* `ceil_cover` bounds the quotient used in `charge`. Every free coordinate and each negative coefficient of a nonnegative coordinate costs (610000 |z| + d − 1) div d. Other coordinates cost zero. `signed_bound`, `charge_bound` and `loss_bound` give the lower bound on the residual sum.

With cost evaluated as 622 D, `objective_bound` gives

    margin − loss ≤ (622 Q) D.

For Q positive, `exact_leaf` gives D ≥ 0 at zero loss and nonnegative margin. `rounded_leaf` gives D > 0 at strictly positive remaining margin, including Q = 10^16. Both rule out D < 0 for the supplied assignment. Strictness at a rounded leaf does not imply an improved universal constant.

## Boundary of the result

The statements assume the row evaluations, normalization, cost interpretation and variable bounds. They do not construct the role model, verify the moment expansion or row indexing, read concrete certificates, check branch coverage, classify supports or prove the reduction from a minimizing law. Outside directions require global stationarity. The single-leaf implication by itself establishes neither a support count nor the six-element conjecture.
