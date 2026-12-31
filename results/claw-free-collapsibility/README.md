# Collapsibility in claw-free graphs

[Catalogue](../../README.md) · [Proof](PROOF.md) · [Lean theorem](../../lean/ClawSharp.lean) · [Formal scope](FORMAL.md) · [Degree three](ODD.md) · [Chains](CHAIN.md)

**✅ Fully Lean verified · Unrefereed · 31 December 2026 UTC**

For a finite simple graph $G$, the faces of $I_n(G)$ are the vertex sets containing no independent $n$-set. Write $C$ for the collapsibility number, $L$ for the Leray number, and $h_\Delta(n)$ for the maximum of $C(I_n(G))$ over claw-free graphs of maximum degree at most $\Delta$.

In *Complexes of graphs with bounded independence number*, the paragraph immediately before [Kim and Lew, Problem 8.2](https://arxiv.org/pdf/1912.12605v1#page=32) asks for the tight collapsibility bound for claw-free graphs, at least in even degree. For all integers $n\ge1$ and $d\ge0$ we obtain
$$
                     h_{2d}(n)=(d+1)(n-1).
$$
The [upper bound](PROOF.md) orders the removal of stars so that the cost is controlled by the degree sum of one independent set. It applies in odd degree as well, giving
$$
             h_\Delta(n)\le (n-1)+\left\lfloor\frac{\Delta(n-1)}2\right\rfloor.
$$
The even-degree examples are the cycle powers from Kim and Lew, Proposition 7.1.

The even-degree formula and the upper bound for all degrees are [proved in Lean](FORMAL.md). Theorems 1.6–1.8 of Kim and Lew cover the small cases $\Delta\le2$ or $n\le3$. Their link estimate controls the original links of independent $(n-1)$-sets. Here we track how links change as faces disappear.

## Degree three · written proof

At degree three, the proposed coefficient $2$ already fails on line graphs. For every $n\ge8$,
$$
 2(n-1)+\left\lfloor\frac{n-1}{7}\right\rfloor\le h_3(n)
       \le\left\lfloor\frac{5(n-1)}2\right\rfloor .
$$
For $8\le n\le14$ the [subdivided tetrahedron](ODD.md) gives the lower bound by an explicit parity invariant. For $n\ge15$ a [chain of rows](CHAIN.md) attains the stated lower bound with equality for both $C$ and $L$ on that graph. The exact value of $h_3(n)$ is open here. These are collapsibility results and do not decide the odd-degree rainbow question.

## Relation to matching complexes

The complex $I_n(L(H))$ of the line graph is the non-matching complex of $H$, whose faces are the edge sets of matching number below $n$. [Holmsen and Lee, Theorem 1.1](https://arxiv.org/pdf/2003.11270v2#page=2) give Leray bounds $3n-3$ in general and $2n-2$ in the bipartite case for $n\ge2$. For bipartite $H$, [Aharoni, Holzman and Jiang, proof of Theorem 1.7](https://arxiv.org/pdf/1805.09732v2) also give $C\le 2n-2$, since fractional matching number agrees with matching number in that case. [Shan, Lu and Wang, Theorem 2.1](https://arxiv.org/pdf/2609.02621#page=4) prove a homology injection under edge additions preserving bipartiteness. The graphs $H$ here are nonbipartite. For instance the left end path and the two paths from its endpoints to a common right terminal form an odd cycle.

## Finite checks

Both scripts use the standard library in Python 3.10 or newer. Run `python3 -IB verify.py` and `python3 -IB chain.py` in this directory. The finite computations are independent checks of examples.

* [verify.py](verify.py) replays the star removals for every labeled claw-free graph through five vertices, for thresholds from one through one more than the number of vertices. It also enumerates perfect matchings and checks the free pairs in 210 subdivisions with $8\le n\le12$, testing the initial parity invariant at $n=8$.
* [chain.py](chain.py) constructs 15 chains with $2\le k\le6$ and $s\in\{0,1,6\}$, finds the perfect matchings directly, and checks all distinct residual sets of matchings after the first queries. It replays the remaining elementary collapses for $k\le4$ and computes the reduced rational homology of the dual nerve for $s=0$, $2\le k\le5$.

### Output of `verify.py`

```text
filtrations 4955
graphs 841
minimal_nonfaces 6843
pair_collapses 16830
parity_tuples 104976
stars 43855
steps 64631
subdivisions 210
```

### Output of `chain.py`

```text
elementary collapses 1764
graphs 15
nerve faces 3024
nerves over rationals 4
perfect matchings 138
residual systems 3660
trees replayed 468
```
