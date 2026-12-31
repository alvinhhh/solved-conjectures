# Formal statements for the subgroup series

The Lean sources use the namespace `SharpSeries`. Start with
[SharpAnswer](../../lean/SharpAnswer.lean) for exact counts and
optimization, and [SharpCompatible](../../lean/SharpCompatible.lean)
for a supplied collection of codes. The ambient group is finite
abelian, written additively. Assume $A$ is nonempty throughout.

## Objects being counted

[SharpFamilies](../../lean/SharpFamilies.lean) represents sets in
$G/H$ by their full inverse images. Thus `spread H A` is $A+H$ and
`phase H A` is its period subgroup in $G$. In `Cover H A B`, the
set $B$ contains zero and is $H$-periodic. Every $x$ is of the form
$a+b$ with $a\in A$ and $b\in B$, and any two such $a$ differ by an
element of $H$. This is exactly unique representation in $G/H$.
The set `codes H A` consists of these $B$ and `count H A` is its
cardinality. The subgroup `common H A` intersects their periods.

[SharpSteps](../../lean/SharpSteps.lean) records a series as its
initial period subgroup followed by an ordered list of pairs $(K,L)$.
The predicate `Allowed` permits a zero or partial initial period. At
the current subgroup $H$, a pair requires $H<K<L$, injectivity of
the map $A_H\to A_K$ (`Thin H K A`) and $L\le P(K)$.
The list must finish at $G$. The predicate `Full` requires all period
steps to be full. The stronger `Greedy` also requires $K$ to equal
`common H A` at each injection.

[SharpKeep](../../lean/SharpKeep.lean) defines `family A s` by retaining
exactly the normalized complements satisfying $B+H=B+K$ at every
injection. For any allowed series $s$, the theorem
[`family_card`](../../lean/SharpCard.lean) identifies its cardinality with `bound A s`, including the initial
period factor. The argument counts sections fixing the zero coset,
recovers the section from a lifted code and iterates the bijections.
The factor at a period step $K\le L$ is
$[L:K]^{|G/L|/|A_L|-1}$ with the ratio calculated in the natural
numbers. The tiling identities justify the division at each step
where the factor is used.

## Exactness and comparison

For nonempty $A$, `candidate A` is the deterministic period walk
with $|G|$ steps of fuel. It uses the mathematical set of all
complements at each quotient. The implementation of an enumeration
algorithm is outside the formal statements.

* `exact_family` equates numerical equality with retaining every code.
  `exact_candidate` equates equality for an allowed series with being
  the candidate. The theorem `candidate_iff` tests existence by
  validity of that one candidate.
* `dichotomy` gives the strict alternative when this test fails.
  On success the candidate has at least as many pairs as every full
  series and is termwise contained in it over their common length.
  Each other allowed series counts at most $1/m$ of the codes for
  positive $m$ satisfying `Spacing G m`. The theorems `spacing_two`
  and `spacing_three` provide $m=2$ in general and $m=3$ for cyclic $G$.
* `divisor_of_exact_count` says that when one series counts every
  complement, every allowed series count divides the total. The
  translation lemmas in [SharpShift](../../lean/SharpShift.lean)
  remove the need to assume $0\in A$ in this statement.

## Optimization and simultaneous compatibility

`Spans A` requires $0\in A$ and generation of $G$. Under this
hypothesis `Reduced` on an allowed series asks for full periods and
no intermediate productive subgroup strictly inside an injection.
`normalized_classification` characterizes reduced series by the
property that any allowed series retaining their entire family is the
identical series. It also produces a reduced enlargement of each
given family with a multiple of its count. The proof uses the two
local exchanges and recovers a reduced series from its family.
`optimum` and `cyclic_optimum` give an optimizer whenever a series
exists. They include the loss bound for nonreduced series and the
forced common-period choices at productive steps.

For the [joint test](JOINT.md), `Supplied A C` requires a nonempty
set of normalized complements. The theorem `compatible_iff` for
$A\ne G$ tests whether one allowed series retains all of $C$.
`hull C` must be proper, and `FreePath A C` requires that the tile
period operator and the common period operator of the supplied images
have no common proper fixed point. The proof in
[SharpCap](../../lean/SharpCap.lean) and
[SharpCompatible](../../lean/SharpCompatible.lean) restricts tile
periods to the hull of the supplied codes. The theorem
`least_kernel` proves both attainment of this hull as the final
injection kernel and its inclusion in every possible final kernel.
`compatible_generating` removes the hull test for `Spans A`.

The numerical examples, the proper-subgroup optimization and lift
classification, the overlap distribution, the sharp Helly bound and
the tuple-counting algorithms are proved or checked separately in the
accompanying text and Python files.
