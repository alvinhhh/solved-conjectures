# When a finite semigroup has a complete mapping

[Catalogue](../../README.md) · [Criterion and proof](PROOF.md) · [Table algorithm](ALGORITHM.md) · [Decision program](decide.py) · [Tests](verify.py)

**🟡 Partial Lean · Unrefereed · 26 December 2026 UTC**

A complete mapping is a permutation $f$ for which $x\mapsto xf(x)$ also permutes the semigroup. Given the full Cayley table of any finite semigroup, **existence is decidable in deterministic polynomial time**. The main step is an exact criterion for Rees zero-matrix semigroups. These are [Problems 15.9 and 15.10 of Araújo, Bentz, Cameron, Hendrey and Kinyon](https://arxiv.org/pdf/2608.25092v1#page=60).

## The test

For a Rees zero-matrix semigroup with group $G$ and $n$ by $m$ sandwich matrix, first route $m$ units from each row to the columns along nonzero entries, with $n$ units arriving at each column. Reject if this is impossible. If it succeeds, accept whenever $mn$ is even or $G$ admits a complete mapping.

In the remaining case project the supported entries to the cyclic Sylow 2-quotient. Use every support edge from row to column, and also its reverse wherever the chosen flow is positive. Label the forward edges by the projection and the reverse edges by its negative. **Accept exactly when some directed cycle has nonzero label sum.** The sum need not generate the quotient, or even have order two.

Equivalently, the total label weighted by the integral flow must vary over the feasible flows. A directed simple cycle of nonzero sum changes that total by adding one unit on its forward edges and subtracting one on its reverse edges. Conversely, the difference between any two feasible flows decomposes into such directed cycles relative to the first flow. Thus any feasible starting flow works. The direction restriction matters. An upper triangular three-by-three support forces the entire flow onto the diagonal, even if some undirected square has nonzero alternating sum.

The [proof](PROOF.md) constructs the required transversal by exchanging selected pairs along a cycle and factoring two regular bipartite multigraphs. The [decision algorithm](ALGORITHM.md) explains how to recover the data from the multiplication table, including the quotient, without constructing the transversal. It covers all five promised classes in Problem 15.10. The time bound refers to decision on an explicit table.

## Relation to earlier results

The [source paper](https://arxiv.org/pdf/2608.25092v1) gives the principal-factor reduction in Theorems 4.1 and 4.4, the zero-free case in Theorem 5.1, the group quotient and lift in Lemmas 5.3 and 6.3, and the support and parity results in Theorem 6.2, Lemma 7.3 and Theorem 7.5. Its Theorems 7.11, 7.14 and 7.17 give sufficient routing conditions, and Theorem 7.19 gives a negative test. The [example over $C_8$](PROOF.md#a-distinction-from-the-sufficient-routing-tests) separates the directed cycle criterion from those sufficient tests.

[Dong's Lemma 4.4](https://github.com/Horace-Maxwell/ai4math-results/blob/a9c15a2d3bd9974a9bde05ca278fdcc2e28d8f5a/papers/brauer-complete-mappings/note.pdf) uses a signed cycle construction in the Brauer setting. [Ma and Zhang](https://doi.org/10.5281/zenodo.24369100) also treat identity sandwich matrices over $S_2$ and $S_3$. The switch here uses just one feasible cycle and allows any nonzero gain in a cyclic 2-group, including gains of order greater than two.

Related special cases include [Brandt semigroups over the two-element group](https://github.com/SCOPE-Science/SCOPE2026/blob/213b68b61c092f4355816dd0f2f5120641e70332/2026/10/19/complete-mappings-of-brandt-semigroups-over-the-two-element-grou--a68a108d1885/RESULT.md), [one missing position over the trivial group](https://github.com/SCOPE-Science/SCOPE2026/blob/213b68b61c092f4355816dd0f2f5120641e70332/2026/11/02/exact-complete-mapping-counts-for-one-defect-combinatorial-rees--c50ee7c8be3c/RESULT.md) and [rectangular groups over $C_2$](https://github.com/SCOPE-Science/SCOPE2026/blob/213b68b61c092f4355816dd0f2f5120641e70332/2026/11/08/exact-transversal-counts-for-rectangular-groups-over-c-2--6264cf1f154b/RESULT.md). The criterion concerns existence, leaving enumeration separate.

## What Lean verifies

[ZeroPressure](../../lean/ZeroPressure.lean) and [ZeroCertificate](../../lean/ZeroCertificate.lean) prove an obstruction for the actual multiplication on triples with an absorbing zero. The certificate in `ReesPressure.obstruction` uses an odd-kernel quotient with a unique nonzero involution, odd index sizes, a permutation of index pairs, ranks and potentials.

To obtain that certificate when every cycle sum vanishes, match the $m$ copies of each row to the $n$ copies of each column according to the flow. This gives the index permutation. Assign each strong component a distinct rank in topological order. Every matched pair has equal ranks since both directed arcs exist there. Internal labels are differences of vertex potentials. The formal proof forces every selected cell to have equal endpoint ranks, computes the nonzero group sum, and derives a contradiction.

[ZeroSwitch](../../lean/ZeroSwitch.lean) proves the exact row, column, support and symbol identities for each exchange, including the wrap label, coordinate bounds and disjoint deletion intervals. It works on natural representatives before modular reduction. Finding the certificates, assembling the exchanges, lifting the multiset, reducing to principal factors and proving the overall classification and complexity bound are written arguments.

From the repository root run

~~~sh
(cd lean && lake env python3 -B check.py ZeroCertificate ZeroSwitch)
python3 -B results/rees-zero-criterion/verify.py
~~~
