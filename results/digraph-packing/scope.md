# Exact checks for Wojda’s digraph packing bound

For integers `n ≥ 2m ≥ 4`, let `q = floor(n/m)`. The proposed packing bound is
`e(A) ≤ n−m` and `e(B) ≤ 2n−q−1`. Both digraphs are loopless and can contain
opposite arcs. A packing is a bijection that maps no source arc to a target arc.

## Reproduction

Use Python 3.10 or later. The checker needs only the standard library and
reads no data files.

```sh
python3 -IB verify.py
python3 -IBO verify.py
```

Both commands run the same checks. Any failed check raises an exception and
returns a nonzero exit status.

## Arithmetic

The checker uses integers and rational numbers throughout. It represents a
polynomial by its nonzero coefficients indexed by pairs of exponents.
Multiplication keeps every term. Identity checks compare all coefficients,
including those above the degree of the claimed expansion. After translating
variables to start at zero, nonnegative coefficients and a positive constant
certify strict positivity on the entire nonnegative quadrant. A zero constant
is allowed only for weak inequalities, with strictness checked separately
where required.

- Section 1 includes the exceptional margins in (2) at orders 5, 7 and 9,
  uniform bounds for small trees and the initial sparse subsets, and 1,404
  residual calculations for `2 ≤ m ≤ 13`, `2m ≤ n ≤ 6m+1`, `1 ≤ t ≤ q`.
- Sections 2–3 include the ordered-pair bounds for degree-two markers and
  size estimates for the chosen leaves. These estimates assume the indicated
  vertices and orientations can be chosen.
- Section 4 checks 90 endpoints of (9). It considers every possible count of
  isolated markers at the endpoints of both affine pieces in the external
  degree. For leaves it derives rows A–D from (6)–(8), compares the full
  bivariate coefficient tables and checks orders 12–17 separately. A second
  evaluation uses fractions for 17,048 parameter choices with `m = 3, 4, 5`
  and `4 ≤ q ≤ 7` before the row simplifications.
- Section 5 checks all 11 greedy deletion bounds, the isolate estimates,
  both parity columns in Section 5.3 and the tails in (12). It includes 1,874
  finite leaf checks, covering the tie at order 7, both order-8 exceptions
  and the improved cap at order 9. The finite arithmetic can include degree
  data that no digraph realizes.

## Digraph controls

- For every one of the 4,096 digraphs on four labeled vertices, test the
  exchange conclusion for every eligible initial set of size one or two,
  every eligible pool and each positive threshold through `w+2`. The
  counts of starting configurations for `k ≤ w`, `k = w+1` and `k = w+2`
  are 2,340, 4,096 and 3,748 respectively.
- Check nine prescribed tree images and extend them to full packings.
  Separate examples cover product equality, a mixed star and the isolated
  triples at orders 9–11. Each extension search stops with an error if it
  visits more than 2,048 nodes.
- In 20 fixed repair examples, enumerate the distinct images of the free
  endpoints of each arc and, when needed, the reserved leaf’s parent.
  Each such injection extends to the same number of bijections. The 43,064
  local injections give exact expected costs. For every example with at most
  seven free vertices, independently try endpoint swaps on all full free
  bijections, 15,744 in total, and compare all four cost contributions.
  The largest expected cost among these examples is `5/3`.
- For all 56 admissible pairs `(n,m)` through order 17, construct the inward
  stars and a target with `2n−q` arcs. Check that the target’s central vertex
  has no possible preimage by semidegree counts. Through order 8 also test
  all 132,624 bijections directly. For every single-arc deletion from every
  target, verify an explicit packing, 1,217 in total.

The polynomial checks establish the stated algebraic inequalities on their
specified ranges. The graph checks concern only the instances and sizes
listed above. The induction, general exchange argument, existence of the
source prescriptions and sufficiency of the repair rules still rely on the
mathematical proof.
