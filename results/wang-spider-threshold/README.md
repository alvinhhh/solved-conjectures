# The last tie for the balanced spider

[Catalogue](../../README.md) · [Written proof](PROOF.md) · [Lean theorem](../../lean/SpiderWang.lean) · [Exact checks](verify.py)

**✅ Fully Lean verified · Unrefereed · 11 December 2026**

Fix the number $p\ge5$ of leaves of a tree. Which tree on $n$ vertices has the most connected zero forcing sets? Zipeng Wang asked when the balanced spider, with all arms attached to one vertex and their lengths as equal as possible, permanently beats every tree with multiple branch vertices.

**Answer.** Write $h=\lfloor(p-2)^2/4\rfloor$. The least such order is

$$
n_{\mathrm{sum}}(p)=ph+3.
$$

At $ph+2$ exactly two trees tie up to isomorphism. One is the balanced spider. The other has two adjacent branch vertices with $\lfloor p/2\rfloor$ and $\lceil p/2\rceil$ arms respectively, all of length $h$. From the next order onward the balanced spider is the unique maximizer. For example, with five leaves the two trees tie at order 12 with 160 sets each.

**Key idea.** Merge two groups of arms and spend the vertex saved on extending a shortest arm. If the groups have sizes $a,b$ and the arm has length $d$, the gain divided by the product of the other lengths is at least $1-(a-1)(b-1)/d$. The zero-gain case one order below the threshold determines both extremizers.

## Question and prior work

- Zipeng Wang, [*Resolution of Open Problems on Connected Zero Forcing Polynomials of Trees and Unicyclic Graphs*](https://doi.org/10.5281/zenodo.24645996), manuscript in release v1.0.0, 29 November 2026. See [Conjecture 6.1](https://github.com/MiroMeowCat-dev/connected-zero-forcing-polynomials/blob/v1.0.0/paper/main.tex#L367-L369) and [the definition, Lemma 3.6 and Proposition 3.7](https://github.com/MiroMeowCat-dev/connected-zero-forcing-polynomials/blob/v1.0.0/paper/main.tex#L163-L188). Wang gave the tie construction for all $p$ and the thresholds for $5\le p\le8$. The general upper bound and the classification of every maximizing tree at the last tie are proved here.
- Sanjay Mukherjee and Papi Ray, [*On the connected zero forcing polynomial of finite trees*, v3](https://arxiv.org/pdf/2611.10985v3), Theorems 3.5 and 5.8 and Lemma 5.15, give the factorization, balancing and a four-leaf merger. Their Theorem 5.17 and [related work on greatest trees](https://www.trureturing.org/research/mukherjee-ray-greatest-tree/) concern coefficientwise comparison. Wang’s question concerns the total at $x=1$.
- Boris Brimkov, Randy Davila and Houston Schuerger, [*Connected forcing density and related problems*](https://arxiv.org/html/2507.11194v1#Thmthm17), Proposition 17 and Theorem 18, enumerate connected forcing sets in spiders and trees.
- An [earlier Lean proof](https://github.com/the-omega-institute/trureturing/blob/37b05ea488618245123144ca0e15fcf0e999172d/D5/S3/Combinatorics/Graph/ZeroForcing/GreatestTreeObstruction.lean#L185-L391) uses a strict total comparison for $n\ge p\binom p2+1$ in its argument against coefficientwise domination. The threshold here is sharp.

**Novelty review, 11 December 2026 (Pacific time).** Before the proof and again before release, searches covered the original tagged manuscript and current branch, arXiv revisions, Zenodo, DataCite, OpenAlex, GitHub, indexed discussions and the [reference catalogue](https://github.com/1337isnot1337/solved-conjectures/tree/68cd93d755cb0263d3aaec2acce9d6334cb2c87e). Queries combined the authors and titles with “permanent coefficient-sum dominance threshold”, “balanced spider”, “multi-hub”, and “connected zero forcing polynomial”. A further check for the Lean release included the [updated catalogue](https://github.com/1337isnot1337/solved-conjectures/tree/080f6dbb8651f7b48dcdc600b2a7ac0d657a94d5) and public proofs of related coefficientwise comparisons. No earlier general threshold or tie classification surfaced. Unindexed and recent work may be missing.

## Lean proof

[`Spider.wang_conjecture_6_1`](../../lean/SpiderWang.lean) proves that $ph+3$ is the least $N\ge p+2$ for which the balanced spider strictly beats every eligible tree of stem order at least two at every $n\ge N$. The comparison uses $Z_C(1)$. The quantifiers cover all finite simple trees with $n$ vertices and exactly $p$ leaves, and every labelling of the balanced spider. [`balanced_iff`](../../lean/SpiderResults.lean) requires positive arm lengths summing to $n-1$ with pairwise differences at most one.

[SpiderFort](../../lean/SpiderFort.lean) defines a legal force and success by a finite sequence of forces. [`ZC_one`](../../lean/SpiderWang.lean) groups connected successful initial sets by cardinality from $1$ to $n$. [SpiderDecomposition](../../lean/SpiderDecomposition.lean) proves that the hull of the branch vertices is connected and derives the arms of an arbitrary tree. [`multiHub_iff_stem`](../../lean/SpiderWang.lean) proves that this hull has at least two vertices exactly when there are two distinct branches.

[SpiderArms](../../lean/SpiderArms.lean) and [SpiderCount](../../lean/SpiderCount.lean) count the admissible prefixes. [Spider](../../lean/Spider.lean) optimizes over a larger family of length profiles that also permits empty groups. The minimum-length argument singles out one occurrence and allows other arms of the same length. [SpiderMaximum](../../lean/SpiderMaximum.lean) transfers the bound to trees. The [witness constructions](../../lean/SpiderWitness.lean) realize the extremal profiles.

[`sum_maximum` and `last_two`](../../lean/SpiderWang.lean) give the equality cases up to graph isomorphism. Both displayed trees attain the maximum at $ph+2$, and they are nonisomorphic. At every later order only the balanced spider attains it. [`has_balanced` and `eligible_spider`](../../lean/SpiderResults.lean) supply a comparison tree throughout this range.

The [pinned checker](../../lean/README.md) recompiles all 14 modules, audits their named declarations and replays each module in the kernel. The permitted axioms are `propext`, `Classical.choice` and `Quot.sound`.

## Reproduction

Use the [pinned Lean 4.35.0 setup](../../lean/README.md) and Python 3.10 or later. From the repository root run

```sh
(cd lean && lake env python3 -B check.py SpiderWang)
python3 -B results/wang-spider-threshold/verify.py
```

The program checks all 191 nonpath trees through order 10 by testing their vertex subsets, and 115,600 two-group identities with sizes and lengths from 1 to 4. A separate dynamic program checks all orders from $p+2$ through $ph+2+2p$ for each $5\le p\le12$. The last nonpositive gaps occur at orders 12, 26, 44, 74, 110, 162, 222 and 302. The proof is independent of these finite tests.

AI systems derived and formalized the argument, then independently checked the proof and its correspondence with the conjecture.
