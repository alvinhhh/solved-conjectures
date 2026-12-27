# Orders of the vertices and the variance of excedances

**🟡 Partial Lean · Unrefereed · 27 December 2026 UTC**

Daniel Yaqubi and Madjid Mirzavaziri ask [Question 8.5 on page 12](https://arxiv.org/pdf/2612.39302v1#page=12) of *Excedances of graph-supported permutations and the order of the vertices*. A permutation sends each vertex to itself or a neighbor. Its weight is $x^{\mathrm{cyc}}y^{\mathrm{fix}}$ for fixed $x,y>0$. An excedance is a vertex sent to a later vertex in the chosen order. The question asks for the orders that minimize or maximize the variance of this count, and for a better lower bound on the chromatic number from the minimum.

## Finding the orders

The [cycle-rank algorithm](ALGORITHM.md) gives all extremal classes, including every tie, and constructs a representative of each. The classes are determined by the signed sums of comparisons around fundamental cycles, using the paper's equivalence of orders. For cycle rank $r$ the search uses $2^{O(r^2\log(r+1))}$ candidates for the minimum and at most $4^{3r}$ for the maximum. With positive rational parameters the entire procedure takes the corresponding factor times a polynomial in the input length.

Even with the uniform law, [finding any optimal order is NP-hard](HARDNESS.md) in each direction. For the minimum this holds on connected four-colorable graphs of clique number at most three. For the maximum it holds on connected bipartite graphs.

There are direct descriptions for [complete multipartite graphs](ORDERS.md) and [wheels](WHEELS.md). For example, a minimum on a complete multipartite graph has each part in a circular interval, and every such order is a minimum. If all parts have equal size, the maximum requires a periodically repeated permutation of the parts.

## Inferring the chromatic number

Write $q$ for four times the minimum variance minus the variance of the fixed-point count. Let $B$ be the expected sum of squared lengths of permutation cycles of length at least three and $O$ the expected number of odd cycles of length at least three. These are the two cycle moments used in Theorem 5.2 of the paper.

* If $18(q-O)>B-9O$, the graph needs at least four colors. [The proof](PROOF.md) gives the corresponding inequality with coefficient 12 for all graphs. Both [coefficients are sharp](SHARP.md) for every fixed pair of positive parameters, even under connectivity and girth restrictions.
* On [six vertices](FINITE.md) the sharp three-color coefficient is 22 uniformly over positive parameters and 33 when both parameters are at least one.
* An additional [trace statistic](CLIQUE.md) gives lower bounds on clique number and hence on chromatic number. A separate [edge-moment test](ORDERS.md) can certify more colors than the largest clique.

## Verification

[ScalarSigns](../../lean/ScalarSigns.lean) bounds the minimum over vertex orders for weighted simple cycles by averaging explicit signed orders. [ScalarVariance](../../lean/ScalarVariance.lean) proves the variance version for a finite law satisfying the cycle reversal and counting identities. The [specialization](PROOF.md) to the paper's permutations and all the other results above are written proofs.

Run the following standard-library checks from this directory.

```sh
python3 -IB verify.py
python3 -IB orders.py
python3 -IB hardness.py
```

[verify.py](verify.py) checks the two-moment refinements, the wheel, the clique-cycle inequalities on five vertices and the edge-moment table. [orders.py](orders.py) compares the two general circulation lists with exact optima. [hardness.py](hardness.py) tests the order reductions on small instances.

[Catalogue](../../README.md)
