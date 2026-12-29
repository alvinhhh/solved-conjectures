# Partial inner automorphisms of order-decreasing maps

[Proof and counts](PRODUCTS.md) · [Finite checks](verify_regressive.py) · [Exact list](../../lean/RegCatalogue.lean) · [Multiplication](../../lean/RegJoin.lean) · [Boolean cases](../../lean/RegMeet.lean)

On a finite chain, a regressive map only moves points downwards. What changes of domain can its partial inner automorphisms make? For all regressive maps, their partial analogues, and the order-preserving partial case, the answer is a pair of partitions with matching labels. An extra output label can survive only if a spare input above it can test the required equality. In the order-preserving case that input must lie in the same gap.

This gives a structural answer to the six regressive cases of [Araújo et al., Problem 7.8](https://arxiv.org/pdf/2605.00041v1#page=24) from [reference 26, §14.1](https://doi.org/10.1007/978-1-84800-281-4_14). The other three cases in that section are covered by the [earlier chain results](PROOF.md). The broader problem remains open here.

## Formal statements

* [RegChain](../../lean/RegChain.lean) models $F$ on the given finite pointed chain with the order test off. Adjoining a new bottom representing undefined gives $PF$ with the test off and $PC$ with it on. The test only compares positive outputs.
* [RegTrace](../../lean/RegTrace.lean) follows a product through its prefix constraints. [RegChain.catalogue](../../lean/RegCatalogue.lean) gives a bijection with the actual monoid of graphs of partial inner maps from [InnerDefs](../../lean/InnerDefs.lean). Its evaluation is given by RegChain.catalogue_rel. Interchanging the two partitions gives the converse graph. [RegChain.Data.product_rule](../../lean/RegJoin.lean) computes multiplication by joining the middle partitions and trimming the common roots.
* [RegJ](../../lean/RegJ.lean) and [RegMeet](../../lean/RegMeet.lean) establish the multiplicativity criterion and largest semilattice quotient. RegInterior.classify and RegInterior.boolean give the finite poset and chain cases, including $C$. RegChain.injBoolean handles $IF$ and $IC$ with the same order switch. The operations correspond to intersection.
* The counting formulas, generating functions, examples and identification of names with the book's conventions are given in the written proof.

## Finite checks

Run the following from this directory using Python 3.10 or later.

```sh
python3 -IB verify_regressive.py
python3 -IOB verify_regressive.py
```

Both modes compare the complete graph lists for six families at $1\le n\le4$. The checker constructs all generating graphs directly and closes them under composition. It tests the product formulas on 3,778 ordered pairs, through order three for the partition lists and order four for the Boolean cases.
