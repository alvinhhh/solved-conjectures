# When do consecutive permutation packings have power counts?

[Catalogue](../../README.md) · [Proof](PROOF.md) · [Lean theorem](../../lean/Cutoff.lean) · [Example checker](verify.py)

**✅ Fully Lean verified · Unrefereed · 12 December 2026 UTC**

**Answer.** For a permutation pattern of length $K$ with a positive proper overlap $m$, suppose the prefix and suffix of length $m$ have the same relative order. Let $N(j)$ count permutations covered by $j$ prescribed copies at stride $K-m$, allowing other occurrences. Put $k=N(2)$. The smallest test length that works uniformly over all lengths $K>m$ and all such patterns is

$$
J(m)=
\begin{cases}
4 & m=8,9,\\
5 & m=12,\\
\max(3,\lceil m/3\rceil) & \text{otherwise}.
\end{cases}
$$

For every $J\ge J(m)$, equality $N(J)=k^{J-1}$ forces $N(j)=k^{j-1}$ for every $j\ge1$. At every overlap there is a pattern whose first failure is exactly $J(m)$. For instance, at $m=12$ one pattern starts with $1,3,9,27,108$.

The key constraint is that the increasing map from prefix ranks to suffix ranks moves every position by the same distance. A departure from the power law requires a walk between gaps in the ranks. If the shortest positive walk has $t\ge2$ steps, the physical positions force $m\ge3t+4$ or $m\ge4t$. That bound accounts for the three exceptions.

## Question and prior work

[Blitvić, Kammoun and Steingrímsson, Part I, §7, items 8–9](https://arxiv.org/pdf/2610.29846#page=48) ask related questions about distinguishing packing sequences and constructing powers. The precise optimization problem appears in [*Power sequences and delayed disagreement in consecutive permutation packings*, v1.0.2](https://github.com/palvimaki/permutation-power-classes/releases/tag/v1.0.2), released by Esa-Pekka Pälvimäki. Its [corollary](https://github.com/palvimaki/permutation-power-classes/blob/frontier-lean-v1.0.0/paper.tex#L120-L138) gives the test $\max(3,m+1)$. The [discussion after the delay theorem](https://github.com/palvimaki/permutation-power-classes/blob/frontier-lean-v1.0.0/paper.tex#L252-L261) leaves the best overlap-dependent bound open.

The power criterion and the local merging argument are already in that paper. [Zixuan He, §§2–3](https://doi.org/10.5281/zenodo.24668488) gives the transport of occupied gaps underlying the transitions used here. See also [Scott Schubr on rank transport and product formulas](https://doi.org/10.5281/zenodo.24793270). [Wentao Li’s November 18 construction](https://github.com/VictorLiwentao/math/blob/633514a89a9a77b262f9207021eb0757c4806d97/packing-cutoff/packing-cutoff.tex#L26-L36) already gives the equal-length three-track examples up to cyclically reordering each triple. We use the same idea with shortened tracks for the other residues.

The optimum here is uniform over bases. The best test for each separately prescribed base or pattern length may differ. The [earlier result in the reference catalogue](https://github.com/1337isnot1337/solved-conjectures/blob/080f6dbb8651f7b48dcdc600b2a7ac0d657a94d5/results/blitvic-kammoun-steingrimsson-packing-cutoff/PROOF.md) rules out a single constant for comparing two arbitrary patterns. That comparison lies outside this theorem.

Searches through December 12, 2026 UTC covered the original and revised texts, preprints, citation indexes, mathematical forums, source archives and public repositories. We found no earlier determination of this sharp uniform test. Citation coverage was incomplete. Priority remains unconfirmed.

## Verification

[PackingCutoff.test_iff](../../lean/Cutoff.lean) gives the equivalence for every $m>0$ and $J\ge2$. [WindowCounts](../../lean/WindowCounts.lean) counts permutations of length $m+j(K-m)$ satisfying every prescribed window constraint. [WindowTest](../../lean/WindowTest.lean) proves the equivalence with the walk criterion. [GapBounds](../../lean/GapBounds.lean) and [GapSharp](../../lean/GapSharp.lean) prove the upper bound and give the examples attaining it, including the three exceptional overlaps.

All 13 modules passed a clean Lean 4.35.0 rebuild and kernel replay. The reports for the 119 audited declarations use only propositional extensionality, classical choice and quotient soundness. With [pinned dependencies](../../lean/README.md) installed, run from the repository root

    (cd lean && lake env python3 -B check.py Cutoff)
    python3 -B results/power-cutoff/verify.py

The optional Python checker counts linear extensions of the actual window constraints by choosing each next available position. It checks 642 counts for the examples at every overlap from 1 to 60. The proof of the general bound uses no finite exclusion search.

AI systems derived the sharp bound, formalized the proof and performed independent checks.
