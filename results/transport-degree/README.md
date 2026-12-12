# How many targets can a source reach in an optimal plan?

[Catalogue](../../README.md) · [Proof](PROOF.md) · [Lean theorem](../../lean/TransportExact.lean) · [Integer check](verify.py)

**✅ Fully Lean verified · Unrefereed · 11 December 2026**

**Question.** [Alexander Bruce Johnson and Stefan Steinerberger, *Rigidity of Kantorovich Solutions in Discrete Optimal Transport*, v2, pp. 3–5](https://arxiv.org/pdf/2311.18764v2#page=4) ask how far a source degree in an optimal plan can exceed $\lceil n/m\rceil$. There are $m$ sources of mass $1/m$ and $n\ge m$ targets of mass $1/n$. The degree counts targets receiving positive mass from the source. We use the cost hypothesis of their bound (1), with the cross indices as in the rectangle argument in §3.1. For distinct rows $i,i'$ and distinct columns $j,j'$ it requires

$$
C_{ij}+C_{i'j'}\ne C_{ij'}+C_{i'j}.
$$

**Answer.** For $2\le m\le n$, the greatest possible degree of a single source is

$$
\boxed{\left\lceil\frac nm\right\rceil+m-2}.
$$

Every optimizer for every real cost matrix satisfying the condition obeys this bound. For each pair of sizes there is such a matrix and an optimizer attaining it. For $m=1$ the only source reaches all $n$ targets. Thus for $m\ge2$ the worst-case excess is exactly $m-2$. The upper bound in (1) is sharp when $m$ does not divide $n$ and improves by one when $m$ divides $n$.

**Key idea.** Each target shared by the selected source must involve a different partner. To use every partner, give each one a designated target to share with the selected source, then fill the remaining columns in order. The resulting support contains no four corners of a rectangle. A cost matrix with zeroes on the support and distinct powers of four elsewhere certifies optimality and the cost hypothesis.

## Average source and target degrees

The same cost condition gives a sharp asymptotic answer to [Johnson and Steinerberger's discussion of (2) and (3), §2.2](https://arxiv.org/pdf/2311.18764v2#page=4). Let $D$ be the maximum number of positive entries minus $n$, over all admissible costs and all their optimizers. The greatest mean degrees are attained together and equal $n/m+D/m$ and $1+D/n$. Put

$$
U=\min_{h\in\mathbb Z,\ h\ge1}\left(\frac{(h-1)n}{2}+\frac{m(m-1)}{2h}\right).
$$

Then $D\le U$ and $D/U\to1$ as $m\to\infty$, **uniformly over all $n\ge m$**. In particular $D\sim m\sqrt n$ when $n=o(m^2)$. For $m\ge3$ and $n\ge\binom m2$ the exact value is $D=\binom m2$. Also $D(1,n)=0$ and $D(2,n)=n\bmod2$.

The binary upper bounds are Roman's, and the unweighted pair range is Čulík's. [Chen, Horsley and Mammoliti](https://arxiv.org/html/2202.05507v2) give sharper finite results and the unweighted transition asymptotics. The transport constructions keep every claimed incidence positive at the prescribed uniform margins. They allow tied optimizers.

[Proof and prior work](AVERAGES.md) · [Lean theorem](../../lean/AverageUniform.lean) · [Exact arithmetic checks](verify-averages.py)

## Scope and prior work

The maximum ranges over all admissible costs and all their optimal plans. A cost tie on a longer cycle is allowed. The [three-by-three example](PROOF.md#why-ties-matter) shows that restricting to a single vertex of the optimal face can miss a larger degree. The questions about typical costs and the analogous maximum for unique optimizers remain separate.

- The [v2 note on page 1](https://arxiv.org/pdf/2311.18764v2#page=1) recalls the existence of a sparse optimizer. [Hosseini and Steinerberger (2022)](https://doi.org/10.5802/crmath.392) also give a degree bound for a suitable optimizer. Both statements allow other optimizers for the same costs.
- The subfamily $n=qm-1$ has classical antecedents. [Balinski’s 1973 ISMP abstract, printed p. 8](https://www.mathopt.org/ISMP-Programs/ismp1973_abstracts.pdf#page=10) includes these margins after scaling, taking all $k_i=q$. See also [Balinski (1974)](https://doi.org/10.1007/BFb0121240). [Etkind and Lev, p. 4](https://arxiv.org/pdf/2207.08116v4#page=4) credit Klee and Witzgall for the vertex counts in both $qm\pm1$ families. When $n=qm-1$, the construction reduces to a tree with $q-1$ private targets per source and $m-1$ shared targets forming a star after contraction. We make no novelty claim for this family by itself.
- [Loukaki (2023)](https://arxiv.org/abs/2202.00639) and [Etkind and Lev](https://doi.org/10.1007/s11856-025-2722-5) study total support sizes of rectangular arrays. The one-source extremum concerns a single row and permits optimal plans with cyclic support.

**Literature check, 12 December 2026 UTC.** Searches before and after the construction covered revisions, indexed citing papers, arXiv, mathematical forums and public repositories, including the [reference catalogue](https://github.com/1337isnot1337/solved-conjectures). Search terms included the source title, Kantorovich rigidity, source degrees, transportation polytopes, rectangular doubly stochastic matrices, uniform margins and rectangle-free supports. We found no prior formula for this maximum for every pair of sizes under the stated cost condition. Coverage of recent and unindexed work is incomplete.

## Verification

[TransportModel](../../lean/TransportModel.lean) and [TransportUpper](../../lean/TransportUpper.lean) rule out positive rectangles and prove the upper bound in column units. [TransportCoupling](../../lean/TransportCoupling.lean) constructs the plans. [TransportCost](../../lean/TransportCost.lean) supplies real costs and proves optimality. [TransportExact](../../lean/TransportExact.lean) proves the equivalence with uniform probability margins and combines both directions in `Transport.exact_maximum`. Its `IsGreatest` statement includes attainment. For $m\ge2$ its value is written as $\lfloor(n-1)/m\rfloor+m-1$, equal to the displayed formula.

After fetching the [pinned dependencies](../../lean/README.md), run from the repository root

```sh
(cd lean && lake env python3 -B check.py TransportExact)
python3 -B results/transport-degree/verify.py
```

The first command rebuilds the five modules with Lean 4.35.0, audits 22 registered declarations and replays each module in the kernel. The permitted axioms are `propext`, `Classical.choice` and `Quot.sound`. The independent Python check fills the residual columns greedily with integer masses. It covers all $1\le m\le n\le40$ and four larger pairs including $(7,2000)$. For each pair of rows it checks that all column differences are distinct, testing every rectangle simultaneously. No finite test is used to infer the all-sizes theorem.

For the [mean-degree bounds](AVERAGES.md#verification), run

```sh
(cd lean && lake env python3 -B check.py AverageUniform)
python3 -B results/transport-degree/verify-averages.py
```

This includes the original five modules. The combined check covers 34 modules and 127 named declarations with the same axiom policy. The short prime interval estimate uses the [adapted PrimeNumberTheoremAnd sources](../../lean/third-party/PrimeNumberTheoremAnd/PROVENANCE.md) under the [Apache License 2.0](../../lean/third-party/PrimeNumberTheoremAnd/LICENSE).

AI systems developed and formalized both transport arguments and performed independent checks.
