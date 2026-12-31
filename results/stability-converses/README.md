# Two counterexamples to the converses of the stability criterion

**Priority correction · 31 December 2026.** AccelerateHumanity’s [25 December counterexamples](https://github.com/AccelerateHumanity/open-math-swarm/blob/4e23852852d96ec96d60c656b807cb4930bfff46/work/p17/2301_04252_Problem_7_18/writeup.md) already settle both parts of Problem 7.18. The first uses injective maps that are not onto. The second uses a product with an idempotent-free semigroup. See also the [earlier Lean proof](https://github.com/AccelerateHumanity/open-math-swarm/blob/4e23852852d96ec96d60c656b807cb4930bfff46/work/p17/2301_04252_Problem_7_18/solution.lean). We withdraw the priority claim and exclude this entry from the original count. The proof below gives examples with the minimum possible number of generators and includes finite presentations.

[Catalogue](../../README.md) · [Proof](PROOF.md) · [Lean](../../lean/Stability.lean) · [Word checks](verify.py)

**✅ Fully Lean verified · Unrefereed · 29 December 2026 UTC**

[Problem 7.18 of Araújo et al.](https://arxiv.org/pdf/2301.04252v3#page=52)
asks which implications in [Theorem 2.16](https://arxiv.org/pdf/2301.04252v3#page=10)
reverse outside regular semigroups. **Neither does.** Both failures
occur without idempotents and with only two generators.

* In the positive cone of the Klein bottle group, the Mitsch order
  and natural conjugacy are equality. The principal left ideals of
  $c$ and $ct$ witness failure of stability.
* A two-letter construction records the action on the natural numbers
  and the occurrences of an adjacent pair of letters. Its tag prevents
  every idempotent, hence every copy of the bicyclic monoid. Two
  distinct words give naturally conjugate elements comparable in
  the Mitsch order.

The [proof](PROOF.md) includes two finite presentations. It also
explains how the first negative answer follows from an earlier
example of [East and Higgins](https://arxiv.org/pdf/1906.02313v2#page=4)
and credits the classical positive cone.

## Verification

[Stability.lean](../../lean/Stability.lean), namespace `StabilityGaps`,
proves `first_failure` and `second_failure` for the two concrete
semigroups. The latter proves absence of idempotents. The generic
lemma `no_monoid_map` rules out even a multiplicative map from any
monoid into such a semigroup. The definitions allow equality or
internal witnesses, accounting for the identity adjoined in the paper.

`two_generators` and `lift_two_generators` prove the generator
claims. The lemma `one_stable` proves stability with one generator.
The second example uses `low n` and `high n` for tag values $n+1$.
The proof of `three_relations` works in any semigroup. The presentations,
the observation about arbitrary positive cones, and the consequence
for finite images are written arguments.

With the [pinned Lean project](../../lean/README.md), run this from the repository root.

```sh
(cd lean && lake env python3 -B check.py Stability)
```

From this directory, run `python3 -IB verify.py` to check words up to length 12 in the first
example and 10 in the second. The [checker](verify.py) also verifies
the displayed equations on arbitrary natural-number inputs by
representing each action as $n\mapsto u+\max(0,n-v)$.
