# The two formal counterexamples

[StrongConj.lean](../../lean/StrongConj.lean) imports only `Init`. The [declaration list](../../lean/proofs.json) includes all 73 named definitions and results. The proofs use Lean's standard logical foundations, including classical choice.

## Problem 6.15

The carrier has exactly the constructors `z`, `e` and `x`. The operation absorbs zero and sends every pair of nonzero elements to `e`. The file proves associativity, absence of an identity, the exact square and idempotents, local group equations for every product, nonregularity of `x`, and stabilization at the idempotent square used for the omega operation.

The order on idempotents has just the strict pair `z < e`. Condition (A) holds. The point `x` lies outside the square and its square is nonzero, refuting (B).

All conjugator and swap quantifiers range over the four-element identity extension. Admissibility tests every left multiplier and restricts witnesses for zero to zero or one. Theorems `c_iff`, `strong_iff` and `trace_iff` identify the relations with equality of idempotent squares. Theorems `natural_iff`, `primary_iff` and `primaryStar_iff` identify the other relations with equality of elements. The closure allows any finite chain. Thus the negative results exclude all witnesses, including any use of the identity. See `separation_example` and `distinct_containments`.

## Problem 6.13

The full transformation monoid on `Vertex` uses composition in order of application. The file proves the monoid equations, regularity by choosing preimages, countable infinitude of the carrier by injections both ways, and connectedness by a common forward iterate with possibly different step counts. The equivalence `strongO_equations` relates the pointwise predicate to the four transformation equations.

For length functions satisfying `n + 2 ≤ s n` and `n + 2 ≤ t n`, `common_criterion` characterizes strong o-conjugacy by unbounded intersection of their ranges. Every system uses the same carrier. Depths start at zero for the first arm vertex. Unused positions at depth at least the designated arm length map directly to the root as extra one-edge arms. The proof treats these positions explicitly. This changes the presentation of the connected examples in the source.

The three sequences are `2*n + 2`, `n + 2` and `2*n + 3`. Theorems `even_all` and `all_odd` give explicit adjacent witnesses. Theorem `not_even_odd` excludes arbitrary endpoint witnesses by forcing a common arm length. Theorem `strongO_not_transitive` concludes the counterexample in a regular monoid.

## Limits

The file does not prove the general containment criteria for arbitrary semigroups in W or epigroups, the bounded-fibre countable submonoid construction, or Problems 6.12 and 6.14. Countability here refers to the transformation domain. The full transformation monoid itself is not asserted to be countable.
