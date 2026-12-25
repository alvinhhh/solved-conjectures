# Five consecutive sums of uniform variables

[Catalogue](../../README.md) · [Proof and vertices](PROOF.md) · [Lean theorem](../../lean/WindowAnswer.lean) · [Exact checks](verify.py)

**✅ Fully Lean verified · Centered hull and integer criterion · Unrefereed · 25 December 2026 UTC**

Chaudhary and Khandelwal give ten small cases of the centered five-point window in [the supplement to *Sums of two dependent uniform random variables*, p. 5, after Corollary S3.1](https://arxiv.org/src/2610.24197v2/anc/supplement.pdf#page=5). They report that a general description is unknown.

Let $I,J$ each be uniform on $\{0,\ldots,m-1\}$, with arbitrary dependence, and suppose $I+J-(m-1)$ lies between $-2$ and $2$. Multiply its five probabilities by $m$ and list them in order. The resulting region is the convex hull of

$$
\{(a,b,c,d,e)\in\mathbb Z_{\ge0}^5:
 a+b+c+d+e=m,\quad 2a+b=d+2e\}
$$

with **one exception**. When $m\equiv2\pmod4$, discard $(m/2,0,0,0,m/2)$ before taking the hull. Every retained vector has a realization using a single permutation.

The [vertex rule](PROOF.md) requires just four planar polygons and a possible additional vertex. The vertex counts are $1,2,5,5,9,6,9,9,9,10$ for $m=1,\ldots,10$. For $m\ge11$ the count is

$$
5+4\,\mathbf1_{\{m\text{ odd}\}}+4\,\mathbf1_{\{3\nmid m\}}+
3\,\mathbf1_{\{m\equiv2\pmod4\}}.
$$

For continuous uniform marginals on $[0,1]$, the centered description together with the authors' one-sided windows and [Theorem 2.2](https://arxiv.org/pdf/2610.24197v2#page=5) gives a membership test on any five equally spaced sites, allowing zero probabilities.

## Prior work and verification

- The support argument and the planar midpoint argument use Theorem S3.1 and Lemma S3.2 of the supplement. [Nordh, Theorem 15](https://gustavnordh.com/perfskolfinal.pdf#page=10) translates the integer displacement problem to perfect extremal multi Skolem sets. This translation permits repeated displacements. The [binary X-ray criterion of Li, Liu and Yao](https://arxiv.org/pdf/2608.01442v2#page=12) concerns a different restriction on the coordinates. A targeted prior-work search found no earlier general description of this window. Coverage is incomplete.
- [WindowClass](../../lean/WindowClass.lean) proves the permutation criterion in both directions. [WindowSpace](../../lean/WindowSpace.lean) starts with actual doubly stochastic matrices and proves the reduction to the band. [WindowAnswer](../../lean/WindowAnswer.lean) proves the hull equality for every size. The vertex list, its count and the continuous five-site consequence have written proofs.
- From the repository root run `(cd lean && lake env python3 -B check.py WindowAnswer)` and `python3 -IB results/centered-five/verify.py`. The checker compares the integer criterion with a band permutation search, constructs a permutation for every generator, and certifies the vertex sets by integer supporting planes through size 32. It checks the count against the endpoint rule through size 10,000.
