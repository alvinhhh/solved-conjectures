# Two conditional arithmetic contradictions

See [the geometric argument](GEOMETRY.md) for the derivation of the hypotheses. The two formalizations cover different cases of a minimal intersection of the convex hulls.

## Five-vertex determinant obstruction

[TradeDet.lean](../../lean/TradeDet.lean)

`TradeDet.impossible` assumes integers \(0\le s<r\), \(1\le t\le r'\),
\(rt-r's=1\), a common integer basis \((u,v,e)\) of determinant \(\pm1\),
and four ambient integer normals with entries in \([-1,1]\). Take \(O=0\),
\(a=tu-sv\), \(b=-r'u+rv\), \(Z=a+b-u-v\), \(P=Z+e\), and \(Q=P+u+v\).
Each row below must give its indicated point a strictly larger value than
each comparison point.

| Normal | Point | Comparison points |
| --- | --- | --- |
| \(f\) | \(P+v\) | \(P,Q,b\) |
| \(g\) | \(P+u\) | \(P,Q,a\) |
| \(h\) | \(a+b\) | \(a,b,Q\) |
| \(k\) | \(Z\) | \(O,b,P\) |

In basis coordinates the proof derives the four sign patterns and
\(F\ge s+t,\ G\ge r+r'\). In particular, the comparisons with \(O,b\)
force both planar entries of \(k\) to be negative, including when
\(r-s-1=0\) or \(t=1\). The proof gives
\(\det(f,g,h)\ge6\) or \(\det(f,g,k)\le-6\) in those coordinates.
Lagrange’s identity bounds each ambient determinant squared by 27,
and the basis change preserves its square. This yields a contradiction.

The geometric reduction to this configuration, the construction of the
basis and coefficients, exclusion of the four points, and existence of
separating ternary normals remain external. The tetrahedron case is separate.

## Tetrahedron heights and small volumes

[TradeHeight.lean](../../lean/TradeHeight.lean) proves the arithmetic contradiction in the last two sections of the geometric proof. The endpoint is `TradeHeight.impossible`. It is conditional on the lattice and row data described below. It does not state the colored hull conjecture.

### Inputs from the handwritten argument

* Choose a coordinate attaining the maximum H of the least age-two numerators. Normalize the generator to first numerator 1 and sort the other three as b ≤ c ≤ d. The rows in this order are X, Y, W, Z. The determinant uses X, Y, Z.
* `Generator` requires n ≥ 4, positive b, c, d below n, integral age, and nonzero reduced coordinates at every height from 1 through n−1. These come from the cyclic quotient and its injective projections. `Interior` requires one multiple of age one.
* The row inputs are the congruences Y ≡ bX and Z ≡ dX modulo n, zero column sums, and absolute determinant n². The explicit six-term determinant uses column indices 0, 1, 2.
* All entries are bounded in absolute value by H. Every age-two height s satisfies H ≤ s, and each entry of Z is bounded in absolute value by the reduced numerator sd mod n. These are exactly the parts of the choice of H and inequality (1) used here. One can also take H to be the largest absolute entry and put its row first.

The geometry leading to these inputs remains by hand, including minimality, facet normals, the lattice quotient, the row identities, the exclusion and maximum-ratio argument for (1), and the choice and relabeling of coordinates.

### Proof in Lean

`grid` uses N = ⌊(n−1)/(b+1)⌋ and k = ⌊Nc/n⌋. It tries (k+1)/N and then k/(N−1), proving the strict inequalities by integer arithmetic. `grid_residues` reduces the four numerators. `early` and `first_height` handle the generator, its double, and the grid alternative. `lift_entry` and `height_le_two` force Y = bX if H > 2, contradicting the determinant.

`det_bound` bounds the six terms separately. This gives n² ≤ 48, sufficient for n ≤ 6. At five it gives 25 ≤ 24 once one row is bounded by one. At six the interior height is at most three, and the residue constraints exclude each possibility. At four the interior height is one, and congruence plus the zero sum forces every first-row entry to be even. Subtracting X from Y and Z gives row factors 2, 4, 4. The determinant would be divisible by 32, contradicting its absolute value 16. This avoids any assumption of row primitivity. `small_volumes` combines these cases.
