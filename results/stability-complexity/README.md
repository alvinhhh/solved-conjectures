# The complexity of committee stability

[Catalogue](../../README.md) · [Proof](PROOF.md) · [Lean theorems](../../lean/StabilityComplexity.lean) · [Exact checks](verify.py)

**🟡 Partial Lean · Unrefereed · 25 December 2026 UTC**

[Scriven and Kohli, page 25, first direction](https://arxiv.org/pdf/2611.02325v2#page=25) ask how hard it is to decide whether a stable committee exists, particularly around $(1/2,1/2)$. Every voter reports a strict ranking. An outsider blocks a committee of size $k$ if a fraction at least $p$ of voters all rank it above the same set of more than $(1-r)k$ winners.

**At $(1/2,1/2)$ existence is $\Sigma_2^{\mathrm P}$-complete.** The classification below covers every fixed rational pair, with the number of seats and the explicit rankings as input.

| Voter and winner thresholds | Deciding existence |
|---|---|
| $0<p\le r<1$ | $\Sigma_2^{\mathrm P}$-complete |
| $0<r<p\le1$ | Polynomial time |
| $r=1$ and $1/2<p<1$ | $\mathrm{NP}$-complete |
| $r=1$ and either $p\le1/2$ or $p=1$ | Polynomial time |

For $p>r$ the large-committee guarantee follows from [Song, Nguyen and Lin, Theorem 2](https://arxiv.org/pdf/2506.22133#page=3). Here we give an explicit cutoff. Every profile has a stable committee once $k>27/(p-r)^3$. A fixed point and a rounding argument control one prefix per voter, regardless of the number of candidates. For $p\le r<1$, cyclic rankings force the committee to select one label from each of several classes. The remaining challenge tests whether those labels contain a clique.

**One more candidate than seats.** Now at the center, deciding if *some* omission works is polynomial, while checking a *given* omission is $\mathrm{coNP}$-complete. More generally, for $0<p,r<1$ a specified omission is $\mathrm{coNP}$-complete to check. Existence with one omission is polynomial if $p>r$, and $\mathrm{coNP}$-complete if $p<r$. At $p=r=h/\ell$ in lowest terms it is polynomial for $h=\ell-1$ and $\mathrm{coNP}$-complete otherwise, with a finer residue classification in [Section 7](PROOF.md#7-one-omission-and-the-distinction-between-existence-and-verification).

The fixed-pair question differs from varying a threshold with the committee size or electorate. The [ordered preference result](https://github.com/alvinhhh/solved-conjectures/tree/963c3b4560d3326c6104c1a69100a97479692aaa/results/stability-threshold) addresses a separate question on restricted domains.

## Verification

Run `(cd lean && lake env python3 -B check.py StabilityComplexity)` from the repository root.

The [Lean module](../../lean/StabilityComplexity.lean) proves the following finite steps.

* `stable_iff` and `exact_block` give the common-subset and exact-count tests. `forced` proves the joint-predecessor criterion.
* `short_span` and `rotation_bound` prove the circular spacing argument for periodic positive gaps. `Sizes.base` and `Sizes.many` verify the two vote margins. `ring_blocks` applies the spacing result assuming the stated counts for windows.
* `Ordinary.iff_no_rectangle` derives the exact common-row equivalence from ballot counts on an ordinary committee. `Encoding.block_iff` handles the simpler supplied-committee encoding.
* `omission_test` and its supporting lemmas prove the one-omission decision criterion under the capacity inequality.

The election constructions, the counts connecting actual ballots to those hypotheses, the graph and complexity reductions, and the continuous existence argument are written mathematics. The classification itself is not certified end to end in Lean. Polynomial decision for $p>r$ does not rely on computing a fixed point in polynomial time.

The [Python checker](verify.py) uses the standard library on Python 3.10 or newer. Run `python3 -IB verify.py`. It checks small elections by intersecting lower sets of qualifying groups, graph rows, both one-omission constructions, and the comparison counts at $r=1$. Reduced circular examples use small test matrices and shorter circles for exhaustive enumeration. Separate arithmetic checks use the proof's full size conditions. Two negative controls remove the special ballot change or shorten the circle too far. The tests cover finite instances only.
