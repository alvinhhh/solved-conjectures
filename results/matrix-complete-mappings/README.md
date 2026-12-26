# Complete mappings of full linear monoids

[Catalogue](../../README.md) · [Rank layers](PROOF.md) · [General linear groups](GROUP.md) · [Finite checks](verify.py)

**🟡 Partial Lean · Unrefereed · 26 December 2026 UTC**

[Araújo, Bentz, Cameron, Hendrey and Kinyon, Problem 15.1](https://arxiv.org/pdf/2608.25092v1#page=59) ask for explicit complete mappings of the proper principal factors of the full linear monoid and of the whole monoid when possible. The two maps to be made bijective are $X\mapsto f(X)$ and $X\mapsto Xf(X)$.

The construction works at **every proper rank**. It gives the entire matrix monoid over $\mathbb F_q$ in all dimensions $d\ge1$ except dimension one for odd $q$ and dimension two over $\mathbb F_2$. Time is polynomial in the size of the output list including its matrix entries.

The exceptional proper factors have rank one over odd fields or rank two over the binary field. A two-by-two array of complementary subspaces lets us correct the symbol counts by a single exchange, even in the smallest cyclic quotient. Two bipartite matching decompositions then assign all outer indices. At the remaining ranks a matching of complements and a recursive group construction suffice.

## Prior constructions

[Proposition 8.1 and Theorem 8.2 of the source paper](https://arxiv.org/pdf/2608.25092v1#page=36) establish the existence classification and supply anchored constructions. Here the aim is an algorithm avoiding general Rees existence theorems. The group step uses the method of [Wilcox, Proposition 14](https://arxiv.org/pdf/1010.1323v1#page=5). See [GROUP.md](GROUP.md) for the precise connection, the Hall–Paige lifts and the earlier linear group work of Dalla Volta and Gavioli.

The conjugation used in the fibre step specializes [Theorem 5.2](https://arxiv.org/pdf/2608.25092v1#page=13) and [Lemma 6.3](https://arxiv.org/pdf/2608.25092v1#page=19) of the source paper to the identity mapping on an odd kernel. Here we apply it to a balanced multiset before assigning the outer indices. The ordinary matched formula uses the Latin square idea of [Proposition 6.5](https://arxiv.org/pdf/2608.25092v1#page=22).

Related constructions include [Evans on general linear groups in even characteristic](https://doi.org/10.1007/s10623-012-9752-9) and [Wang, Yu and Feng on central quotients of special linear groups](https://arxiv.org/abs/2610.17631v1). [QingCaiA](https://doi.org/10.5281/zenodo.25114675) gives an explicit table on $M_2(\mathbb F_4)$ with the additional property that $X+f(X)$ is a permutation. We impose only the multiplicative condition and make no claim to have first constructed mappings on the unit groups or individual small monoids.

## Verification

* [MatrixMatched](../../lean/MatrixMatched.lean) proves the matched layer formula with an absorbing symbol and the abstract block lift.
* [MatrixStabilizer](../../lean/MatrixStabilizer.lean) proves the stabilizer lift under the representative identities.
* [MatrixRectangle](../../lean/MatrixRectangle.lean) proves the exact row and column multiset identities, the two symbol lists and the bounds for the exchange. Its parameter is $s-1$.

The subspace model, representative choices, group base cases, odd kernel lift, matching decompositions, complexity and final assembly are proved in writing. The registered declarations cover parts of the construction.

Run `python3 -B verify.py` with Python 3.9 or later. The checker compares actual matrices using ordinary multiplication. It tests the full monoids at $(d,q)=(1,2),(3,2),(2,3),(2,4),(2,5)$, rank one in dimensions three over fields of orders three and five, $\mathrm{GL}_3(3)$, and three obstructed group examples. These finite tests supplement the general proof.
