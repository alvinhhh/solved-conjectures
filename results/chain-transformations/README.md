# Partial inner automorphisms of finite transformation monoids

[Catalogue](../../README.md) · [Ordered and partial maps](PROOF.md) · [Regressive maps](REGRESSIVE.md) · [Lean theorem](../../lean/ChainAnswer.lean) · [Finite checks](verify.py)

**🟡 Partial Lean · Unrefereed · 29 December 2026 UTC**

[Araújo et al., Problem 7.8](https://arxiv.org/pdf/2605.00041v1#page=24) ask how their description for all transformations extends to other transformation semigroups. The answer depends on which maps belong to the monoid. In three of the regressive families every partial inner automorphism is a partial identity. In three others it can change the domain, and two labelled partitions record exactly what moves.

Together the two proofs cover **all nine order-related families** in [Ganyushkin and Mazorchuk, §14.1](https://doi.org/10.1007/978-1-84800-281-4_14) and the ambient partial transformation monoid. Problem 7.8 also refers to other semigroups. That broader question remains open here.

## Maps that only move points down

The [six regressive families](REGRESSIVE.md) split into two groups. For $C$, $IF$ and $IC$, multiplication is intersection of subsets. For $F$, $PF$ and $PC$, the [partition rule](PRODUCTS.md) joins the middle partitions and discards labels that cannot survive both steps. The smallest example of a genuine change of domain needs three points in $F$ and just two in $PF$ or $PC$.

## Partial and nondecreasing maps

[The first proof](PROOF.md) gives normal forms, multiplication and counts of elements and idempotents for three families.

* For all partial maps $PT_n$, use labels and disjoint blocks. A label may lie outside every block. Every block without a label costs one extra unit of rank.
* For nondecreasing partial maps $PO_n$, blocks are ordered and may have gaps. The position of each label relative to each block must be respected.
* For total nondecreasing maps $O_n$, the data are selected points and cuts of a chain. The rank of the smallest alternating completion determines realizability.

For example, on three points there are 385 partial inner automorphisms of $PO_3$. They comprise the identity, the map fixing the empty transformation alone, and 383 different block transfers.

| $n$ | $O_n$ | $PO_n$ | $PT_n$ |
| ---: | ---: | ---: | ---: |
| 1 | 1 | 2 | 2 |
| 2 | 6 | 18 | 19 |
| 3 | 36 | 385 | 835 |
| 4 | 363 | 6,362 | 39,625 |
| 5 | 3,490 | 98,639 | 2,328,071 |
| 6 | 31,394 | 1,516,632 | 173,549,137 |

The entries count elements of the respective partial inner automorphism monoids using the formulas in the proof.

## Earlier work

The references immediately before Problem 7.8 include [Fernandes, survey abstract](https://www.researchgate.net/publication/268488714_PRESENTATIONS_FOR_SOME_MONOIDS_OF_PARTIAL_TRANSFORMATIONS_ON_A_FINITE_CHAIN_A_SURVEY) for the ordered cases and [Ganyushkin and Mazorchuk, Chapter 1](https://link.springer.com/book/10.1007/978-1-84800-281-4) for partial transformations. Section 5 of the question paper treats all total maps by value sets, kernel partitions and compatible bijections. See also the [count for all total maps](https://github.com/SCOPE-Science/SCOPE2026/blob/213b68b61c092f4355816dd0f2f5120641e70332/2026/10/25/exact-base-rank-census-for-partial-inner-automorphisms-of-finite--09ec786de42d/RESULT.md).

The [transformation submonoid presentation](https://github.com/alvinhhh/solved-conjectures/blob/ba23457c2feb72870516fdf7a24b77c10b4aa9ae/results/transformation-submonoids/PROOF.md) already applies to all three families. To represent a partial function as a total one, adjoin a fixed point and send every undefined input there. The [endomorphism description](https://github.com/alvinhhh/solved-conjectures/blob/fa68641e3c2309285a3f323ee085a525d40b34d5/results/endomorphism-domains/PROOF.md) also applies to $PT_n$ as the endomorphisms of a pointed set. Here the explicit rank restrictions give lists of all realizable maps without computing the closure of the generators. The increasing partial injection case in the proof illustrates the known inverse-semigroup construction.

A targeted search found no previous list of realizable maps and counts for these three cases. The general question includes other transformation semigroups.

## What Lean proves

[Theorem 3](PROOF.md#3-a-faithful-representation-on-rank-one-maps) gives an isomorphism for monoids of partial transformations closed under restriction to each nonempty whole fibre. [ChainSlices](../../lean/ChainSlices.lean) defines the hypothesis and proves the domain test. [ChainMove](../../lean/ChainMove.lean) proves transport of whole fibres through arbitrary products. [ChainSlices.rank_one](../../lean/ChainAnswer.lean) proves the monoid isomorphism, including recovery of the full graph. The formal statement allows infinite sets.

The explicit classifications for $PT_n$, $PO_n$ and $O_n$, their counts, the specialization of the fibre hypothesis and the comparison with increasing partial injections are written arguments. The total-map proof uses points and cuts independently of the fibre theorem.

For the six regressive families, [RegCatalogue](../../lean/RegCatalogue.lean) gives the list of maps without repetition in the partition cases. [RegJoin](../../lean/RegJoin.lean) verifies their multiplication. [RegMeet](../../lean/RegMeet.lean) identifies the three Boolean cases. The [counts and generating functions](PRODUCTS.md) are written arguments.

## Verification

Use the [pinned environment](../../lean/README.md) from the repository root.

```sh
(cd lean && lake env python3 -B check.py ChainAnswer RegJ RegChain RegTrace RegCatalogue RegJoin RegMeet)
python3 -IB results/chain-transformations/verify.py
python3 -IB results/chain-transformations/verify_regressive.py
```

The rank-one proof covers four modules and 30 named declarations. The regressive cases add six modules and 73 declarations. The only axioms used are `propext`, `Classical.choice` and `Quot.sound`.

The [regressive checker](verify_regressive.py) compares all six lists through order four and tests 3,778 products. The [first checker](verify.py) compares the entire sets of partial bijections obtained by two routes, direct generation and enumeration of the stated models. It also checks the counts. The default covers $O_n$ and increasing partial injections through $n=4$, and $PO_n$ and $PT_n$ through $n=3$. Add `--full` to include $PO_4$. These finite checks do not establish the general classifications.
