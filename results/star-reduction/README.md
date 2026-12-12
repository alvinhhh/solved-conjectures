# When can every arm of a subdivided star be reduced?

[Catalogue](../../README.md) · [Proof](PROOF.md) · [Lean theorem](../../lean/StarReduction.lean) · [Independent table check](verify.py)

**✅ Fully Lean verified · Unrefereed · 11 December 2026**

**Exactly $N=1,2,3,4,5$.** In particular, the two additional positive cases beyond the classical results are 4 and 5. At 6 and 7, reduction changes the Grundy number even though both positions in each example are winning.

## Question

For a positive integer $N$, play connected subtraction with allowed deletion sizes $I_N=\{1,\ldots,N\}$. A move deletes a nonempty connected vertex set and leaves a connected induced graph or the empty graph. The player unable to move loses. Write $S(A)$ for a center with a disjoint path of $a$ new vertices appended for each entry $a$ of a finite list $A$. A zero adds nothing. The empty list still gives one vertex.

Let $R_N(A)$ replace each entry by its residue modulo $N+1$ and discard zeros. The classification concerns equality of the **full Grundy numbers** for every finite list, without restrictions on degree or arm lengths.

$$
\left(\forall A,\quad G_{I_N}(S(A))=G_{I_N}(S(R_N(A)))\right)
\quad\Longleftrightarrow\quad 1\le N\le5.
$$

Equivalently, adding $N+1$ vertices to any arm, including a new arm starting at length zero, always preserves the value. One direction follows by reducing both lists. In the other direction, subtract whole periods one arm at a time. For $N\ge6$ there is even a fixed list of other arms for which **no** positive period works from length zero.

Antoine Dailly poses this question after Theorem 5.12 of his [2018 thesis summary, §5.2.2, p. 48](https://daillya.github.io/Summary.pdf#page=52). The [French dissertation, §5.3.6, p. 121](https://daillya.github.io/Manuscrit.pdf#page=130) compares a single length with that length plus $N+1$. [§5.7, item 3](https://daillya.github.io/Manuscrit.pdf#page=150) and [CGTC IV, 2023, final slide, item 4](https://daillya.github.io/Slides/CGTC2023.pdf#page=69) emphasize $N\ge4$. The [conclusion, p. 163](https://daillya.github.io/Manuscrit.pdf#page=172) distinguishes global reduction from the smallest preperiod.

**Scope.** Eventual periodicity permits a nonempty exceptional prefix. Even identifying $N+1$ as the least eventual period of an interval attachment sequence would leave the question of equality starting at zero. This result classifies pure reduction on all stars. It gives no sharp general preperiod bound, and makes no classification for arbitrary deletion sets.

## Proof in brief

A proposed identity needs checking only on two arms of lengths at most $2N+1$ and a remaining list of total length below $N$. Outside that range, subtract one period from a largest arm. Center moves either disappear on both sides or have matching values. A cut in the longer arm allows a reply to the shorter position. Induction then gives the same mex. The [proof](PROOF.md) includes the finite criterion, the calculation for small $N$ and a uniform contradiction for $N\ge8$.

| $N$ | Arms | Grundy number | Reduced arms | Grundy number |
|---:|---|---:|---|---:|
|6|$(8,5,1,1,1)$|4|$(1,5,1,1,1)$|7|
|7|$(8,7,2,2)$|6|$(7,2,2)$|8|
|8|$(11,8,1)$|6|$(2,8,1)$|10|

Lean certifies the first two pairs. The last pair is the prior example below, also reproduced by the tree checker. The proof for all $N\ge8$ uses the putative identity on followers, so its formal conclusion is failure of global reduction, without an unconditional formula for the longer star.

## Earlier results and attribution

* For $N=1$ parity suffices, since a leaf or the last vertex can always be removed. For $N=2$ see [Beaudou et al., Theorem 9](https://arxiv.org/pdf/1612.05772#page=5). For $N=3$ see Dailly, Moncel and Parreau (DMP), [*Connected Subtraction Games on Subdivided Stars*, INTEGERS 19 (2019), G03, Theorem 16](https://math.colgate.edu/~integers/tg3/tg3.pdf#page=22). DMP [Theorem 18](https://math.colgate.edu/~integers/tg3/tg3.pdf#page=24) uses $\{1,2,4\}$, which omits the allowed size 3 in $I_4$.
* DMP [Theorem 1](https://math.colgate.edu/~integers/tg3/tg3.pdf#page=6) gives eventual periodicity for a fixed rooted graph and an attached path. [Atlas Lean PR 32882](https://github.com/facebookresearch/atlas-lean/pull/32882) targets that theorem. DMP [Theorem 10](https://math.colgate.edu/~integers/tg3/tg3.pdf#page=13) treats the restricted family $S(1,k,\ell)$ with exceptional cases. The authors give the $N=8$ pair explicitly on [p. 22](https://math.colgate.edu/~integers/tg3/tg3.pdf#page=22) and its repeated shifts on [p. 32](https://math.colgate.edu/~integers/tg3/tg3.pdf#page=32).
* The high range is already implicit in [DMP Claims 15.1–15.2, pp. 18–19](https://math.colgate.edu/~integers/tg3/tg3.pdf#page=18), also in the [preprint](https://arxiv.org/pdf/1807.10468#page=12). For $N\ge8$, take $k=2,N+3$ opposite the $N$-arm. Both residues are $2\le r_N$, so the mex over cuts of the $N$-arm is 6. For the actual index 2, Claim 15.2 gives $N+2$, since the preceding index 1 already has value above $N$. The larger index falls in the last branch since $6<N-1$, yielding 6. That strict inequality fails at 6 and 7.
* Caution is needed in using the printed proof. The disjunction in [Lemma 14, p. 17](https://math.colgate.edu/~integers/tg3/tg3.pdf#page=17) admits $(N,k,\ell)=(8,11,8)$ since $\ell\le N$. Its conclusion contradicts the authors’ own example. Our proof derives the needed diagonal and low values directly from play and uses none of these printed formulas as premises.

**Priority search, 12 December 2026 UTC.** Searches of indexed English and French literature, author pages, citations and public repositories located no earlier proof of the all-star cases 4 and 5, failures at 6 and 7, or complete classification. These cases and the finite criterion are the apparent contribution. Recent, unindexed or differently described work could have been missed.

The closest repository hits involved [CUT arithmetic periodicity](https://github.com/1337isnot1337/solved-conjectures/blob/080f6dbb8651f7b48dcdc600b2a7ac0d657a94d5/results/cut-arithmetic-periodicity/README.md), [star reconstruction by queries](https://github.com/FlareZ123/sniper/blob/0b73f18113a85b18c3e562894e88ab9d9fbd2430/problems/subdivided-star-query-optimality/README.md) and [subgraph compositions](https://github.com/FlareZ123/sniper/blob/0b73f18113a85b18c3e562894e88ab9d9fbd2430/problems/subdivided-star-sum-reconstruction/README.md), [mjkang-estrella/math](https://github.com/mjkang-estrella/math/tree/f7d0080a4ca602f95060c899ecca13a087e0414c) submission 361017 on seeded subtraction on heaps and [Manabe’s three-move games](https://github.com/s66lem/conjectures/blob/96d50a9922f84140a3ca38d4cbece5931afe3e91/results/manabe-subtraction-games/README.md).

## Formal statement and checks

[StarGraph](../../lean/StarGraph.lean) represents the hub and distinct rays explicitly. A vertex at distance $j\ge1$ on arm $a$ has label `tip a (j-1)`. Connectivity means every predicate closed under edges inside the subset propagates from any included vertex to the whole subset. For symmetric adjacency this is equivalent to induced connectivity by taking the reachable set as predicate. It holds vacuously on the empty set. `StarPlay.Move` requires a positive deletion, so the zero in `interval N = range (N+1)` cannot be played. `StarPlay.grundy_mex` derives the game recursion by strict decrease of cardinality. Relabeling a star preserves the legal subsets by bijection and hence the value by induction. Lean uses this concrete representative for each list.

[StarReduction](../../lean/StarReduction.lean) proves `Reduction.classification` directly for this graph with zero residues removed. It includes the harmless $N=0$ no-move game. `Reduction.positive_classification` restricts to the question's domain. `Reduction.row_classification` and `Reduction.no_pure_period` give the row formulation. The [registry](../../lean/proofs.json) lists the declarations audited. The classification uses only `propext`, `Classical.choice` and `Quot.sound`.

To reproduce from the project root with Git, elan and Python 3.10 or later, run

```sh
(cd lean && export LEAN_NUM_THREADS=1 && lake exe cache get && lake env python3 -B check.py StarReduction)
python3 -B results/star-reduction/verify.py
```

The [checker](../../lean/check.py) checks Lean 4.35.0 and the locked package revisions, rebuilds the ten local modules with one worker and warnings as errors, audits 143 named declarations and replays each new object in the Lean kernel. The pinned compiler and imported libraries are trusted. The Python check is independent of the Lean proof. Two separate source reviews also recomputed all 5,068 entries. Those reviews covered the mathematics and formal statements before module renaming. They did not run Lean or constitute external peer review.

AI systems developed and formalized the proof and independently checked the result.
