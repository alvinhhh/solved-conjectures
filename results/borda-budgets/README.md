# Path lengths and removal budgets in Borda drafts

[Catalogue](../../README.md) · [Path proof](PATH.md) · [Budget proofs](PROOF.md) · [Lean theorems](../../lean/DraftGap.lean)

**🟡 Partial Lean · Unrefereed · 25 December 2026 UTC**

Marcin Anholcer, Maciej Bartkowiak, Bartłomiej Bosek and Jarosław Grytczuk pose two questions on [page 15 of *First in, last out: fair drafts along a line and in the long run*, v2](https://arxiv.org/pdf/2612.02800v2#page=15). A word fixes the picking order before agents rank the items. Each agent takes her favourite remaining item and adds its positive Borda score to her total. Each edge requires the fairness test in both directions, for every ranking profile.

## Problem 6.1. The additive error

**The error is bounded by a constant.** Write $\sigma(P_n)$ for the possible lengths when each agent must value her bundle at least as highly as a neighbour's bundle after removal of any one item. For all sufficiently large $n$,

$$
\left\lfloor\frac{9n}{2}\right\rfloor-12
\le \max\sigma(P_n)
\le 3\left\lfloor\frac{3n}{2}\right\rfloor+4.
$$

The lower bound is the authors’ [construction in v1, Theorem 4.3](https://arxiv.org/pdf/2612.02800v1#page=8). Their [v2 estimate](https://arxiv.org/pdf/2612.02800v2#page=1) has error $O(\sqrt n)$. The [path proof](PATH.md) bounds how much neighbouring bundle sizes can differ after a correction for late turns. It also bounds every longest word by 12 picks per vertex and 23 picks per adjacent pair for sufficiently large $n$. The companion paper also asks about the path error in [Problem 9.1](https://arxiv.org/pdf/2611.41596v2#page=16). The exact maximum is undetermined here.

## Problem 6.3. Budgets for arbitrary words

**The unrestricted budget has a strictly smaller leading upper bound than the optimum for permutation rounds.** Fix a graph $G$ on $n$ vertices with every component of order at least three. Let $h_G(m)$ be the least removal budget for a universal word of length $m$, where the test removes any $h$ items from the neighbour's bundle, or the whole bundle if it has fewer items. The authors’ [Theorem 3.4](https://arxiv.org/pdf/2612.02800v2#page=8) gives the leading constant $c_n$ for permutation rounds. The [first construction](PROOF.md#theorem-1-a-gap-even-on-complete-graphs) gives

$$
\limsup_{m\to\infty}\frac{h_G(m)}{\sqrt{m/n}}
\le c_n\sqrt{\frac{2n}{2n+1}}<c_n,
\qquad c_n^2=\frac{2(n-2)(n+1)}{n(n+2)}.
$$

The bound holds even on complete graphs. If $G$ has an independent set of size $q\ge2$, the [second construction](PROOF.md#theorem-2-balanced-totals-on-noncomplete-graphs) gives every agent exactly $T$ picks at every sufficiently large length $m=nT$. Its bound, including lengths between multiples of $n$, is

$$
\limsup_{m\to\infty}\frac{h_G(m)}{\sqrt{m/n}}
\le \sqrt{\frac{2(n-2)(n+1)}{n^2+(n+2)q}}<c_n.
$$

These results rule out the proposed value. **For every fixed connected graph on at least three vertices the normalized budget converges.** The [proof of convergence](CONVERGENCE.md) enlarges long drafts by repeating intervals whose endpoint data agree. It covers every sufficiently large target length. Convergence for disconnected graphs and the exact value of the connected limit remain open here.

## Verification

**Problem 6.1 and the convergence argument are written proofs only.** For Problem 6.3, the [Lean module](../../lean/DraftGap.lean) proves the parameter bounds for the balanced construction in `DraftGap.balanced_parameters`. `DraftGap.paired_defects` proves both directed inequalities assuming the stated bounds on the non-endpoint terms and the paired suffix scores. `DraftGap.ignored_suffix` and `DraftGap.padding_mono` verify the walk calculations for a fully suppressed target suffix and for padding with a nonpositive original terminal height. `DraftGap.separation` derives the strict limsup comparison for a sequence satisfying the eventual budget bound.

The connection between the walks and Borda preferences uses the authors’ [Theorem 2.1](https://arxiv.org/pdf/2612.02800v2#page=6). The construction of the words, their correspondence to the hypotheses in Lean, and the complete-graph calculation are written arguments.

[verify.py](verify.py) checks the defect formula by direct ranking enumeration on 1,149 word–budget pairs. It tests both budget constructions on 175 complete-graph and 595 split-graph cases with 3 to 7 vertices, covering 16,632 directed comparisons. Four negative controls check that specific changes produce positive defects. These finite tests use Python 3.10 or later and its standard library.

```sh
python3 -IB verify.py
python3 -IBO verify.py
```

Run `(cd lean && lake env python3 -B check.py DraftGap)` from the repository root for the formal part.
