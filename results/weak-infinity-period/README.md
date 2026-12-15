# Periodicity and its failure for weak catenary degrees

[Proof](PROOF.md) · [Lean conclusion](../../lean/PeakAnswer.lean) · [Exact tests](verify.py)

**✅ Fully Lean verified · Unrefereed · 15 December 2026 UTC**

## The infinity case of the asymptotic question

In [Remark 4 on page 19](https://vadim.sdsu.edu/reu/2023-3.pdf#page=19) and [§2.7 on page 31](https://vadim.sdsu.edu/reu/2023-3.pdf#page=31) of *t-Delta Sets of Numeric Semigroups* (SDSU REU report, 4 August 2023), Sogol Cyrusian, Alex Domat, Eric Ren and Mayla Ward identify the asymptotics of the weak catenary degree as an open direction.

For a list of positive generators $a_1,\ldots,a_k$, take all nonnegative integer factorizations of $n$. Write $m(u)=\max_i u_i$. The [weak weight from pages 15–16](https://vadim.sdsu.edu/reu/2023-3.pdf#page=15) at exponent infinity is

$$
w(u,v)=\max(m(u),m(v))-\max_i\min(u_i,v_i).
$$

Let $c(n)$ be the least weight threshold that connects every pair of factorizations by a chain, with zero for a fiber of size at most one. This equals the critical weight in the report's decreasing-weight deletion procedure. For a fiber with at least two vertices, the graph stays connected through all deletions strictly above that threshold and is disconnected once all edges at the threshold have been deleted. Equal weights can be processed in any order.

**Result.** Set $A=\sum_i a_i$ and $P=\operatorname{lcm}(A,a_1,\ldots,a_k)$. Then $c(n+P)=c(n)$ for all sufficiently large $n$. The proof works for any positive common multiple. For $n>A(3P+2PA)$ it proves $c(n+P)\le c(n)$, which forces eventual equality. This bound is for the inequality. Neither the least period nor the first index of periodicity is asserted. The result covers all finite nonempty generating lists and addresses the infinity case only.

## Finite powers

For coprime $2\le a<b$ and **every real $1<p<\infty$**, the weak $p$-catenary degree on $\langle a,b\rangle$ has arbitrarily late strict increases at each prescribed positive shift. It cannot have an eventual period. The [finite-power proof](FINITE.md) also gives an exact two-generator formula and the first correction to the limit $b$.

The [Lean obstruction](../../lean/WeakRealAnswer.lean) proves the failure directly on the graphs and gives the strict increases for any function of their least connecting thresholds. The explicit formula and asymptotics are written results. Searches on 15 December 2026 for weak catenary degrees, finite exponents, asymptotics and the authors' later work found no earlier matching obstruction. This is a bounded search.

## Which distance?

[Chapman et al.](https://doi.org/10.1017/S1446788714000330) proved periodicity for the classical catenary degree. Remark 4 explains why their coordinate translations preserve strong weights. The weak weight above can increase under a single-coordinate translation. For example, $(3,0,3)$ and $(0,2,3)$ both have value $21$ for $(2,3,5)$. Their weak weight is zero. Adding one to both first coordinates raises the weight to one. Our proof uses a uniform translation and controls when a single-coordinate translation can replace it.

[Page 56](https://vadim.sdsu.edu/reu/2023-3.pdf#page=56) also uses the notation $c_\infty$ for a different weight, $|m(u)-m(v)|$. Its connectivity threshold is simply the largest successive gap in the heights, or zero if there are fewer than two heights. Periodicity for that convention follows from [Cyrusian et al., Theorem 2.6](https://arxiv.org/pdf/2503.12241#page=6). For $\langle4,6,7,9\rangle$ at $18$ the page 56 threshold is one, and the pages 15–16 threshold is two.

A targeted literature and repository search through 15 December 2026 UTC located no prior periodicity proof for the weak infinity weight on pages 15–16. Coverage is incomplete.

## Verification

[`PeakBasic`](../../lean/PeakBasic.lean) defines the actual weight and its least connectivity threshold. [`PeakAnswer`](../../lean/PeakAnswer.lean) proves the equivalence with finite paths, the monotonicity bound (`PeakChain.step`), the common-multiple theorem (`PeakChain.periodic`), and existence of a positive period even for a one-element list (`PeakChain.eventual`). The formal stabilization argument minimizes the sliding sum of $P$ consecutive degrees. Its change on moving one step is $c(n+P)-c(n)$.

The pinned Lean 4.35.0 replay audits 35 named declarations in five infinity modules and 17 in three finite-power modules with only `propext`, `Classical.choice` and `Quot.sound` permitted. From the repository root run

```sh
python3 -B results/weak-infinity-period/verify.py
python3 -B results/weak-infinity-period/check_finite.py
cd lean
lake exe cache get
lake env python3 -B check.py PeakAnswer WeakRealAnswer
```

The finite tests compare a minimum spanning tree with a computation by overlapping cliques. They also check examples beyond the monotonicity bound. The general statement follows from the proof.
