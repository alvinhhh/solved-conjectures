# A refined ray with total support can come from a non-ray

[Catalogue](../../README.md) · [Proof and general criterion](PROOF.md) · [Lean statement](../../lean/DescentAnswer.lean) · [Exact checker](verify.py)

**✅ Fully Lean verified · The counterexample at factor two · Unrefereed · 25 December 2026 UTC**

Chaudhary and Khandelwal ask in [*Facets of the X-ray polytope of doubly stochastic matrices*, §7(4), p. 32](https://arxiv.org/pdf/2610.30058v1#page=32) whether a normalized potential must be a ray if its spread is a ray with total support. The answer is **no**, even when both tight graphs are connected and have total support.

Take
$$
 u=(0,2,2,4,5,6,7,7,8,9,10),\qquad
 u_m(i)=u(\lceil i/m\rceil),\quad 0\le i\le10m.
$$

The real space $Z$ records the linear equations that keep all ties between minimizing pairs on the same antidiagonal. Its dimension is four for $u$ and three for **every** $u_m$ with $m\ge2$. The latter is the ray condition. Every tight edge belongs to a tight permutation at every size in this example.

The two zero increments of $u$ are responsible for the change. The coarse equations allow the extra direction $\mathbf1_{\{0,2\}}$. After removal of an affine slope, the refined equations require the values on both flat steps to agree. This eliminates the extra direction.

## Scope and related results

**Attribution added 25 December 2026 UTC.** The coarse potential appears in [Chaudhary and Khandelwal’s discussion of cores](https://arxiv.org/pdf/2610.30058v1#page=14). They observe that removing the first increment of their twelve-site example leaves a non-ray. The step that settles their refinement question is to show that spreading the remaining increments produces a ray with total support.

The authors prove forward preservation for connected rays with total support in [Theorem 4.8](https://arxiv.org/pdf/2610.30058v1#page=16). Their [Proposition 4.10](https://arxiv.org/pdf/2610.30058v1#page=16) gives a sufficient condition for the reverse implication and an example where the finer graph lacks total support. Here the refined graph meets the additional hypothesis of their open question.

[The proof](PROOF.md) gives two further results for arbitrary normalized potentials. An exact dimension formula computes the ray condition from the original tight levels and the authors' graph $\Theta(u)$. A separate component criterion determines total support of the spread. Neither decision depends on the factor once $m\ge2$.

[The Lean theorem](../../lean/DescentAnswer.lean) addresses the question by proving the full counterexample at $m=2$. It proves normalization and total support of both potentials, failure of the coarse ray condition, and the refined ray condition over the reals. Total support uses actual permutations. The dimension formula, the extension to every factor and the connectedness statements are written arguments.

I found no previous counterexample meeting the total-support hypothesis in a targeted search. Priority is uncertain.

## Reproduction

From the repository root, use the [pinned Lean toolchain](../../lean/README.md) and run

```sh
(cd lean && lake env python3 -B check.py DescentAnswer)
python3 -IB results/refinement-descent/verify.py
```

The independent checker computes dimensions by exact integer elimination and forces each tight edge in turn in a matching. It also tests both general criteria against small potentials.
