# Two conjugacy classes as coordinates

[Catalogue](../../README.md) · [Proof](PROOF.md) · [Class multiplication](RECTANGLES.md) · [Incidence](INCIDENCE.md) · [Decision procedure](TABLE.md)

**🟡 Partial Lean · Unrefereed · 31 December 2026 UTC**

[Araújo, Kinyon, Konieczny and Malheiro, *Four Notions of Conjugacy for Abstract Semigroups*, Problem 6.17, p. 33](https://arxiv.org/pdf/1503.00915v2#page=33) ask for semigroups admitting coordinates from c-conjugacy paired with trace conjugacy or with the transitive closure of primary conjugacy. In particular they ask when the intersection is equality.

Write $C=\sim_c$, $T=\sim_{tr}$ and $P=\sim_p^*$. Do the labels distinguish elements? Which pairs of labels occur? Can the labels be multiplied independently?

* [Separation criteria](PROOF.md) classify $C\cap P=\Delta$ on every semigroup, and $C\cap T=\Delta$ on the domain of trace conjugacy. The first uses multiplication equations and a commutator subspace. The second uses inverse pairs, maximal subgroups and the group-part map. For a trace criterion on the whole semigroup require it to be an epigroup.
* [Corner criteria](CORNERS.md) use one family of local monoids for both questions on epigroups. A descending chain condition gives a canonical first coordinate. [Finite decision](TABLE.md) takes quadratic time on a promised multiplication table, with matching deterministic query lower bounds.
* [Class multiplication](RECTANGLES.md) classifies full Cartesian coordinates. One label must be constant in that case. A fibre product instead gives two varying coordinates with actual semigroup multiplication and complete rectangles of unbounded size.
* [Incidence construction](INCIDENCE.md) prescribes any bipartite graph on selected rows and columns. One finite aperiodic monoid realizes any given finite graph for both choices of second coordinate at once. The class maps are quotient homomorphisms.

The separation tests are necessary and sufficient conditions on the multiplication. A pair of equivalence classes need not in general be a pair of semigroup quotient labels. The structural constructions give explicit classes where both labels are multiplicative.

In a full Cartesian product, one label is necessarily constant. If we allow missing pairs, even a finite aperiodic monoid can realize arbitrary incidences among selected classes. The prescribed graph is induced on those classes. The construction can have additional classes.

## Relation to earlier work

The five-element monoid in [the proof of Theorem 5.1(c)](https://arxiv.org/pdf/1503.00915v2#page=25) already has separating labels that both vary. In that example $1\sim_c 3$ but $1\cdot2=2$ and $3\cdot2=4$ are in different c-classes, so c-conjugacy does not give a quotient multiplication. [Jack, Theorem 3.3](https://arxiv.org/pdf/2411.16284#page=4) realizes a prescribed partition for each conjugacy individually. Here the incidence theorem controls two partitions simultaneously, with quotient multiplication and both choices of second label in the same monoid.

Without zero the individual relation tests and the standard inclusions already give the separation criteria. See [Araújo et al., §§4–5](https://arxiv.org/pdf/1503.00915v2#page=15). The general tests also cover nonregular semigroups with zero.

The group-part description of trace conjugacy is [Theorem 4.5](https://arxiv.org/pdf/1503.00915v2#page=14). The trace quotient of the semigroup algebra, the contracted criterion and the dense matrix-unit construction are in [Mesyan and Vaš](https://arxiv.org/pdf/1502.03766#page=4), specifically Definition 8 through Example 13. A linear trace on the algebra and the conjugacy relation $T$ are different notions. In a regular epigroup, primary closure reduces to the group parts by [Kudryavtseva, Proposition 3 and Corollary 6](https://arxiv.org/pdf/math/0605698#page=7). Regularity is absent in the general separation tests.

For example, let $S=\{0,x,e\}$ with zero and every product of nonzero elements equal to $e$. Commutativity makes $P$ equality. But $x,e$ have the same group part and are c-conjugate via $e$. So the two tests can differ even for finite commutative semigroups.

## Verification

[Lean](../../lean/ConjugacyCoordinates.lean) proves the full Cartesian classification for $C$ and $P$, with and without zero. [Formal scope](FORMAL.md) lists the statements. The general separation criteria, trace results, corner and incidence constructions, algebra translations and complexity bounds have written proofs.

After [setting up Lean](../../lean/README.md), run `(cd lean && lake env python3 -B check.py ConjugacyCoordinates)` from the repository root.

### Finite checks

Run `python3 -IB verify.py` and `python3 -IB verify_incidence.py`. Both use only the standard library.

* [Table checker](verify.py) tests all labelled associative tables of orders 1–3 and all order-four tables with zero fixed at 0, 564 tables in total. It compares the original equations with the general and corner tests. It uses connected components for the commutator-quotient criterion. The extra 15-element product has 10 c-classes, 12 primary components and 6 trace classes.
* [Graph checker](verify_incidence.py) recovers the three relations directly from multiplication. It checks 177 labelled graphs with at most three vertices on each side and at most six possible edges, including empty sides. It tests both coordinate pairs on 1,796 selected intersections and verifies multiplication on all the quotient labels.

These are finite checks. The arguments above establish the general claims and the complexity bounds.
