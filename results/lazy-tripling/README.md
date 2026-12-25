# Lazy burning in tripled Steiner systems

[Catalogue](../../README.md) · [Proof](PROOF.md) · [Lean family](../../lean/BurnAnswer.lean) · [Lean exceptions](../../lean/BurnSmall.lean) · [Finite checks](verify.py)

**✅ Fully Lean verified · Both tripling results · Unrefereed · 25 December 2026 UTC**

Burgess, Danziger, Jones, Marbach and Pike ask in [Section 5 of *Burning Steiner Triple Systems*](https://arxiv.org/pdf/2608.25627v1#page=19) whether only affine systems among the nondegenerate ones can have a larger lazy burning number after tripling. A system is [nondegenerate](https://arxiv.org/pdf/2608.25627v1#page=13) if all maximal proper subsystems have lazy burning number exactly one less than the full system.

We use Definition 3.6 exactly as printed. It tests maximal proper subsystems once. It does not impose the same condition recursively. The distinction matters here. Each maximal proper subsystem in the 81-point example is itself degenerate. Its rank is three and the full preimage of an affine line is a maximal proper subsystem of the same rank. Our examples also go beyond the projective and affine families mentioned just below Definition 3.6. Their orders are not projective, since $3^{m+1}+1$ is greater than four and congruent to two or four modulo eight.

The paper cites Construction 2.17 and also describes tripling as taking one affine system to the next. We distinguish two operations because they give different answers.

* **Direct product with the three-point system.** This has the affine-to-affine property described in the question. The answer is **no**. For every $m\ge3$ the Bose tripling of $\mathrm{AG}(m,3)$ is nondegenerate and non-affine, yet its lazy burning number increases from $m+1$ to $m+2$ on taking the product. The first example goes from 81 to 243 points, with lazy burning number increasing from four to five.
* **Bose tripling on the Steiner quasigroup.** Following the distinction in [Ma and Zhang](https://zenodo.org/records/24660013), this rule uses the block pattern $x_i,y_i,(x*y)_{i+1}$ on each base block, including all choices of the distinguished third point. The answer is **yes**. For all nonempty finite systems, an increase occurs exactly at orders one and three. In particular, this construction preserves the lazy burning number of every affine system of order at least nine.

[Ma and Zhang](https://zenodo.org/records/24660013) distinguish the two triplings and answer the separate question about ordinary burning. See also [the earlier Bose example](https://github.com/the-omega-institute/trureturing/issues/34982). Their ordinary burning counterexamples leave the lazy question open. We state the two operations explicitly and leave open which the authors intended.

## Verification

[BurnBase](../../lean/BurnBase.lean) uses the equivalent Steiner quasigroup formulation. The [proof](PROOF.md) explains how third-point completion, lazy burning and the Bose blocks translate to these definitions. See also the source paper’s [Theorem 3.1](https://arxiv.org/pdf/2608.25627v1#page=12) and [Theorem 3.5](https://arxiv.org/pdf/2608.25627v1#page=13). [BurnAnswer](../../lean/BurnAnswer.lean) proves `counterexamples`, `order_81` and `bose_preserves`. [BurnSmall](../../lean/BurnSmall.lean) proves `bose_iff` and `bose_exclusivity` for the ranks of the original and tripled system. Finite ranks exist by minimization. The product criterion and the proof that 81 is the least possible counterexample order are written supplements outside the Lean statements.

The [pinned checker](../../lean/README.md) compiled and replayed seven Lean 4.35.0 modules with 40 registered declarations. The axioms used are subsets of `propext`, `Classical.choice` and `Quot.sound`. Run both checks from the repository root.

~~~sh
(cd lean && lake env python3 -B check.py BurnSmall)
python3 -B results/lazy-tripling/verify.py
~~~

The finite check constructs the example, verifies the quasigroup identities and computes the ranks and maximal proper subsystems at order 81. It checks the two tripled examples at order 243 using generators and quotient maps.
