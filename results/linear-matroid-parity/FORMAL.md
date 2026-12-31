# Scope of the machine checks

## Lean

Both files import only Init. With [Lean 4.35.0 and the pinned dependencies](../../lean/README.md) installed, run the following from the repository root.

```sh
cd lean
lake env python3 -B check.py SymmetricFour OptimalIntervals
```

[OptimalIntervals.lean](../../lean/OptimalIntervals.lean) proves the combinatorial part of the collapse lemma. A face is a predicate and the family is defined by feasibility. A certificate supplies a unique optimizer for each feasible face, a size bound for the set of binding constraints, and the fact that retaining only those constraints leaves the same unique optimum. The theorem Model.Cert.interval identifies the entire fiber of the optimizer. Given a finite list covering the feasible faces, Model.Cert.collapses orders and deletes these intervals down to the void family. The certificate hypotheses, including the optimization and dimension arguments, are proved in the manuscripts.

[SymmetricFour.lean](../../lean/SymmetricFour.lean) treats the six matrices over $\mathbb F_2$. A mask in the order $ab,cd,ac,bd,ad,bc$ specifies either a set of generators or a coefficient vector. The four Boolean equations in kills are exactly the four entries of the matrix-vector product being zero. The program sums their joint indicator over all sixteen vectors. The bridge to ordinary matrix rank is the rank-nullity identity $|\ker A|=2^{4-\mathrm{rank}(A)}$. Thus four or more kernel elements mean rank at most two, with equality in the count exactly at rank two. This identification uses ordinary linear algebra outside Lean.

The theorems rank_test and generators check the kernel criterion and the singleton counts. Face quantifies over all coefficient masks supported in the subfamily. The theorems face_iff and downward characterize that family and verify closure under inclusion. The theorem obstruction proves that it admits no sequence of elementary collapses of cost at most two. The direct argument for all characteristic-two fields is in [SYMMETRIC.md](SYMMETRIC.md).

The repository checker audits these eight theorems along with the supporting declarations and replays the proofs. The only dependencies reported across them are propositional extensionality, classical choice and quotient soundness. These two formalizations cover the abstract collapse step and the finite obstruction. The general graph, polytope, matroid and matrix theorems are proved on paper.

## Finite checks

Run these commands in this result directory with Python 3.10 or later. All three scripts use only the standard library.

~~~sh
python3 -IB matching.py
python3 -IB verify.py
python3 -IB diagonal.py
~~~

* [matching.py](matching.py) checks the dimensions of full-support faces after removing cone labels. It covers the 201 simple graphs of orders four through six up to isomorphism, 357 graph and threshold pairs, and 4,395 full-support faces. It also checks complete and balanced complete bipartite examples through order eight and twelve extensions with parallel edges.
* [verify.py](verify.py) checks the 64 supports of the six binary generators directly. It also compares the packing formulas with exhaustive coefficient enumeration in each of 24 fixed examples over $\mathbb F_2,\mathbb F_3,\mathbb F_4$. These give 1,536 supports and 53,910 coefficient vectors. The exposed-face totals in the output count faces sampled by small weights, aggregated across examples and thresholds. This part is a sample. A separate example checks the change of maximum rank under field extension.
* [diagonal.py](diagonal.py) checks the lift identity and compares binary subset ranks with independent pair selections on 3,072 supports in 48 seeded examples. For diagonal dimension at most three the two tests agree at every threshold. In dimension four the program checks the upper estimate and agreement at the rank-two threshold. It also enumerates 256 assignments of four marked labels to a fixed affine plane, computing the six-coordinate Pfaffian coefficients by evaluation on the cube. In the output all 40 cancellations agree with the equal-pairs test. In 36 assignments the maximum selection is strictly larger than half the rounded-up even rank.

### Output of `verify.py`

```text
K4 over F2: 64 supports, 27 faces, 8 facets, minimum free cardinality 3
F2 alternating: 6 families, 384 supports, 384 coefficient vectors, 1274 exposed faces
F3 alternating: 6 families, 384 supports, 4374 coefficient vectors, 1712 exposed faces
F4 alternating: 6 families, 384 supports, 24576 coefficient vectors, 1984 exposed faces
F4 mixed: 6 families, 384 supports, 24576 coefficient vectors, 2533 exposed faces
Diagonal pair: maximum rank 2 over F2 and 3 over F4
```

### Output of `matching.py`

```text
Simple graphs of orders 4 through 6 up to isomorphism 201
Graph and threshold pairs 357
Pairs with a matching of the requested size 284
Full-support faces after cone removal 4395
k=2 complete: 1 faces, bound 3
k=2 balanced: 1 faces, bound 2
k=3 complete: 11 faces, bound 6
k=3 balanced: 1 faces, bound 4
k=4 complete: 337 faces, bound 9
k=4 balanced: 1 faces, bound 6
Parallel extensions checked 12
```

### Output of `diagonal.py`

```text
diagonal dimension 1: 12 families, 768 supports
diagonal dimension 2: 12 families, 768 supports
diagonal dimension 3: 12 families, 768 supports
diagonal dimension 4: 12 families, 768 supports
four marked labels: 256 assignments, 40 cancellations, 36 rank gaps
```
