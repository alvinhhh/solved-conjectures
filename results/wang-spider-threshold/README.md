# The last tie for the balanced spider

[Catalogue](../../README.md) · [Complete proof](PROOF.md) · [Exact checks](verify.py)

**⬜ Written proof without Lean · Unrefereed · 11 December 2026**

Fix the number $p\ge5$ of leaves of a tree. Which tree on $n$ vertices has the most connected zero forcing sets? Zipeng Wang asked when the balanced spider, with all arms attached to one vertex and their lengths as equal as possible, permanently beats every tree with multiple branch vertices.

**Answer.** Write $h=\lfloor(p-2)^2/4\rfloor$. The least such order is

$$
n_{\mathrm{sum}}(p)=ph+3.
$$

At $ph+2$ exactly two trees tie up to isomorphism. One is the balanced spider. The other has two adjacent branch vertices with $\lfloor p/2\rfloor$ and $\lceil p/2\rceil$ arms respectively, all of length $h$. From the next order onward the balanced spider is the unique maximizer. For example, with five leaves the two trees tie at order 12 with 160 sets each.

**Key idea.** Merge two groups of arms and spend the vertex saved on extending a shortest arm. If the groups have sizes $a,b$ and the arm has length $d$, the gain divided by the product of the other lengths is at least $1-(a-1)(b-1)/d$. The zero-gain case at the threshold determines both extremizers.

## Question and prior work

- Zipeng Wang, [*Resolution of Open Problems on Connected Zero Forcing Polynomials of Trees and Unicyclic Graphs*](https://doi.org/10.5281/zenodo.24645996), manuscript in release v1.0.0, 29 November 2026. See [Conjecture 6.1](https://github.com/MiroMeowCat-dev/connected-zero-forcing-polynomials/blob/v1.0.0/paper/main.tex#L367-L369) and [the definition, Lemma 3.6 and Proposition 3.7](https://github.com/MiroMeowCat-dev/connected-zero-forcing-polynomials/blob/v1.0.0/paper/main.tex#L163-L188). Wang gave the tie construction for all $p$ and the thresholds for $5\le p\le8$. The general upper bound and the classification of every maximizing tree at the last tie are proved here.
- Sanjay Mukherjee and Papi Ray, [*On the connected zero forcing polynomial of finite trees*, v3](https://arxiv.org/pdf/2611.10985v3), Theorems 3.5 and 5.8 and Lemma 5.15, give the factorization, balancing and a four-leaf merger. Their Theorem 5.17 and [related work on greatest trees](https://www.trureturing.org/research/mukherjee-ray-greatest-tree/) concern coefficientwise comparison. Wang’s question concerns the total at $x=1$.

**Novelty review, 11 December 2026.** Before the proof and again before release, searches covered the original tagged manuscript and current branch, arXiv revisions, Zenodo, DataCite, OpenAlex, GitHub, indexed discussions and the [reference catalogue](https://github.com/1337isnot1337/solved-conjectures/tree/68cd93d755cb0263d3aaec2acce9d6334cb2c87e). Queries combined the authors and titles with “permanent coefficient-sum dominance threshold”, “balanced spider”, “multi-hub”, and “connected zero forcing polynomial”. No earlier general threshold or tie classification surfaced. Unindexed and recent work may be missing.

## Reproduction

Run from the repository root with Python 3.10 or later and the standard library.

```sh
python3 -B results/wang-spider-threshold/verify.py
```

The program checks all 191 nonpath trees through order 10 by testing their vertex subsets, and 115,600 two-group identities with sizes and lengths from 1 to 4. A separate dynamic program checks all orders from $p+2$ through $ph+2+2p$ for each $5\le p\le12$. The last nonpositive gaps occur at orders 12, 26, 44, 74, 110, 162, 222 and 302. The proof is independent of these finite tests.

AI systems derived and independently checked the argument. No part of the proof is claimed as machine-formalized here.
