# Laplacian energy can fall below twice the vertex cover number

[Catalogue](../../README.md) · [Proof](PROOF.md) · [Lean theorem](../../lean/EnergyAnswer.lean) · [Edge list](witness40.edges)

**✅ Fully Lean verified · Unrefereed · 11 December 2026**

**Conjecture N2b is false.** A connected graph on 40 vertices has 160 edges, independence number 7 and Laplacian energy at most 64. The proposed lower bound is 66.

Take a $4\times4$ array. Join two cells when they differ in both coordinates. Add three disjoint eight-vertex cliques. Choose one vertex from each of the four blocks and join the four chosen vertices in a cycle. Before adding this cycle, each block has all its nonzero Laplacian eigenvalues at least 8. Adding edges preserves this lower bound on the subspace perpendicular to the four block indicators. The final mean degree is exactly 8.

## Source and scope

Tristan Cazenave, [*Lemmas and Conjectures in Spectral Graph Theory*, v2](https://arxiv.org/pdf/2611.03879v2#page=4) (2026), §2, Table 1, row 40 and [§10, pp. 23–24](https://arxiv.org/pdf/2611.03879v2#page=23). For each simple connected graph on $n\ge2$ vertices with $m$ edges and independence number $\alpha$, the conjecture asks whether

$$
\sum_{i=1}^n |\mu_i-2m/n| \ge 2(n-\alpha),
$$

where the $\mu_i$ are the eigenvalues of the ordinary Laplacian, with multiplicity. The right side is twice the minimum vertex cover size.

[Energy.N2b_false](../../lean/EnergyAnswer.lean) negates this universal assertion. The [graph](../../lean/EnergyBase.lean), [graph parameters](../../lean/EnergyWitness.lean), [spectral bound](../../lean/EnergySpectrum.lean) and [positive semidefinite certificate](../../lean/EnergyPSD.lean) are all formalized. The infinite family and the strict improvement to energy below 64 in the [written proof](PROOF.md) are supplementary. We make no claim that order 40 is minimal.

## Prior work

For adjacency energy, [Kumar and Pragada, Theorem 1.2](https://arxiv.org/pdf/2607.19817#page=2), prove the corresponding lower bound. For regular graphs the two energies agree. [Stevanović, Stanković and Milošević (2009)](https://match.pmf.kg.ac.rs/electronic_versions/Match61/n2/match61n2_395-401.pdf) gave graphs whose Laplacian energy is smaller than their adjacency energy. That comparison leaves open how the Laplacian energy compares with twice the vertex cover number. The bounds involving vertex cover in [*On Laplacian energy in terms of graph invariants*](https://www.sciencedirect.com/science/article/pii/S0096300315008450) are upper bounds.

Searches on 11 December 2026 (Pacific time) covered both preprint versions, the author's archives, citation indexes, the Duhamel–Cazenave corpus, public counterexample collections, arXiv, Zenodo, GitHub, mathematics forums and the [reference catalogue](https://github.com/1337isnot1337/solved-conjectures/tree/080f6dbb8651f7b48dcdc600b2a7ac0d657a94d5). We searched by statement number and by the independence-number and vertex-cover formulations. We found no earlier resolution of N2b. These searches cannot establish priority.

## Reproduction

With [Lean 4.35.0 and the pinned dependencies](../../lean/README.md) and Python 3.10 or later, run from the catalogue root

```sh
(cd lean && lake env python3 -B check.py EnergyAnswer)
python3 -B results/laplacian-energy/verify.py
python3 -B results/laplacian-energy/gram.py
```

Lean rebuilds five modules, checks the declarations and replays the proofs in the kernel. The only permitted axioms are `propext`, `Classical.choice` and `Quot.sound`. The two Python checks use only the standard library. [One](verify.py) derives the characteristic polynomial by integer matrix powers and compares the generated edge list with the supplied file. [The other](gram.py) reads that file and checks a clique cover, an independent set and all 1,600 entries of a sum-of-squares certificate. Neither computation is an assumption of the Lean theorem.

AI systems constructed the counterexample and family, formalized the disproof and independently checked the mathematics and the correspondence to the paper.
