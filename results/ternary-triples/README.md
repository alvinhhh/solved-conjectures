# Johnson–Ravi Problem 7.1 · The maximum number of mixed additive triples

[Catalogue](../../README.md) · [Proof](PROOF.md) · [Lean theorem](../../lean/JohnsonRavi.lean) · [Audited declarations](../../lean/proofs.json)

**✅ Fully Lean verified · Unrefereed · 11 December 2026**

**Yes.** Johnson and Ravi’s construction attains the maximum for every pair of feasible sizes, including the full range of [Problem 7.1, p. 16](https://arxiv.org/pdf/2611.37848v1#page=16).

In $V=\mathbb{F}_3^n$, let $N=3^n$. Choose subsets $A,B$ of respective sizes $s,t$ independently. Write $g_n(s,t)$ for the maximum number of ordered triples $(a,b,b')\in A\times B\times B$ satisfying $a+b=b'$. Zero shifts, repeated entries and overlap between the sets are allowed.

For $2\le s\le N$ let $h$ be the least power of three at least $s$ and put $r=t\bmod h$. For every $0\le t\le N$,

$$
g_n(s,t)=s(t-r)+r^2-(h-s)\max(0,r-h/3,2r-h).
$$

For $s=0$ the count is zero. For $s=1$ the maximum is $t$, attained by the zero shift.

Laura Johnson and Ananthakrishnan Ravi ask about $4\le s<N/3$, $0<t<N$ and $h\nmid t$ in [*The additive triple spectrum in* $\mathbb{F}_3^n$, v1](https://arxiv.org/abs/2611.37848v1). Their [Proposition 5.1](https://arxiv.org/pdf/2611.37848v1#page=13) supplies the lower bound. The new step is the matching upper bound for arbitrary sets and all scales. This determines the maximum without classifying all maximizing pairs or all intermediate counts.

## Why the upper bound holds

A shift costs one unit for each point of $B$ it sends outside $B$. Put $\ell=h/3$. After complementing $B$ when necessary, the proof splits at $t=\ell$ and $t=2\ell$. Small sets use the total of $t^2$ ordered pairs. In the middle range, projection along a line of minimum overlap leaves enough distinct pairs to apply induction in the quotient. In the remaining range, a Fourier estimate forces many shifts into a common hyperplane. Induction on its three slices and a real inequality for their sizes supply the required loss. Both recursions divide the ambient order by three.

For example, $n=5$, $s=31$ and $t=109$ give $h=81$, $r=28$ and $g_n(s,t)=3245$. The upper bound from Theorem 5.3 of the paper is $3349$.

## Prior work

The paper’s Remarks 5.4 and 5.5 cover residues $1,h-1$ and the case $s=4$, $r=6$. Other restricted results include the following.

- [Lluis Eriksson’s note](https://github.com/lluiseriksson/frontier-knowledge-hub/blob/060d467fef46df6c127dbb0cc4dd39eb5ae54df5/contributions/2026-11-30_additive-triple-spectrum-f3n-problem61-resolution/NOTE.md) discusses the subspace case and $h=9$ under a different problem number. Our proof uses no assumption that all shifts lie in a small subspace.
- [TrureTuring’s dossier](https://www.trureturing.org/research/johnson-ravi-problem-7-1-small-shift-maximum/) reports all sizes from 4 to 27 and selected residues modulo 81. For $28\le s\le81$ the reported families include distances $\min(r,81-r)$ from 2 through [26](https://github.com/the-omega-institute/trureturing/blob/fbff456e9afd559c24c23f3d91415347b715fb6d/D5/S0/FiniteGeometry/JohnsonRaviLowResidues/TwentySix.lean), plus [distance 27 for 29 and 30 shifts](https://github.com/the-omega-institute/trureturing/blob/fbff456e9afd559c24c23f3d91415347b715fb6d/D5/S0/FiniteGeometry/JohnsonRaviLowResidues/DistanceTwentySeven.lean).
- [Computational checks](https://github.com/BhavJain07/open-problems-results/blob/be99a124b9fc8b1f671f04413300b631588eaae3/results/fresh72h-triples/STATUS.md) report exhaustive testing in dimension three and a heuristic search in dimension four.

A search on 12 December 2026 UTC included the [arXiv record](https://arxiv.org/abs/2611.37848), the [Lean4Human target](https://github.com/lean4human/L4H-20261210-200954-B6D0-JohnsonRaviAdditiveTripleMaximum/tree/90cf25d6333d6bf310716c7863aa234dd33f2e2b), the [reference catalogue](https://github.com/1337isnot1337/solved-conjectures/tree/080f6dbb8651f7b48dcdc600b2a7ac0d657a94d5), and public code, commits and issues. We found no earlier general resolution in those sources. Indexing can lag and the argument is unrefereed.

## Formal statement and reproduction

`JohnsonRavi.maximum` proves that the formula is the greatest element of the set of attainable counts. `JohnsonRavi.sharp` gives both the universal bound and a pair attaining it, for any finite vector space over `ZMod 3`. Only the two size bounds are required.

- Specialize to `Fin n → ZMod 3`. [Dimension.lean](../../lean/Dimension.lean) gives cardinality $3^n$ and establishes $\ell<s\le3\ell$ for $\ell=3^{\lfloor\log_3(s-1)\rfloor}$. Thus $h=3\ell$ even when $s$ itself is a power of three.
- [Counts.lean](../../lean/Counts.lean) sums the number of $b\in B$ with $b+a\in B$ over $a\in A$. The bijection to the paper’s triples appends the unique third coordinate $b'=a+b$.
- The two natural subtractions in [the correction](../../lean/Partial.lean) implement the maximum with zero. [Attainment.lean](../../lean/Attainment.lean) proves the balance with the correction added back, so the final subtraction in `target` is exact.
- [Projection](../../lean/TernaryProjection.lean), [the Fourier estimate](../../lean/TernaryFourier.lean), [the slice decomposition](../../lean/TernaryHyperplane.lean) and [the numerical lemma](../../lean/SliceNormalized.lean) feed into [strong induction](../../lean/JohnsonRavi.lean). Lean uses real correlations grouped by linear form for the Fourier estimate. The written proof uses complex characters and gives equivalent estimates for the numerical lemma.

With Git, [elan](https://github.com/leanprover/elan) and Python 3.10 or later, run from this result directory

```sh
cd ../../lean
lake exe cache get
lake env python3 -B check.py JohnsonRavi
```

The checker rebuilds 26 local modules with Lean 4.35.0 and [pinned dependencies](../../lean/lake-manifest.json), treats warnings as errors, checks 207 named declarations for dependencies outside `propext`, `Classical.choice` and `Quot.sound`, and replays each module in the Lean kernel.

AI systems developed and formalized the argument and performed independent checks.
