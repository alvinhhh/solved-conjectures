# Even cycles with pendant edges

[Catalogue](../../README.md) · [Proof](PROOF.md) · [Regular colorings](REGULAR.md) · [Lean theorems](../../lean/PendantAnswer.lean) · [Checks](verify.py)

**🟡 Partial Lean · Unrefereed · 27 December 2026 UTC**

Let $C_{2\ell}^k$ be an even cycle with $k$ leaves at one vertex. In the ordinary two-color diagonal Ramsey problem, for $\ell\ge4$ and $k\ge1$ the answer is
$$
R(C_{2\ell}^k)=\max\{3\ell+k-1,\ 2\ell+2k-1\}.
$$

[Low and Kapbasov, Conjecture 4.2](https://ajc.maths.uq.edu.au/pdf/94/ajc_v94_p221.pdf#page=12) predict the first expression for $k<\ell$ and the star Ramsey number for $k\ge\ell$. The proof gives the entire first range and the midpoint. Above the midpoint the star prediction fails when $k+\ell$ is odd.

The remaining small cases in the original theorem start at $\ell=5,\ k=4$, where the answer is 18. At the midpoint the answer is $4\ell-1$, including 19 for $\ell=k=5$. Both ranges are asked about in [§7.2 of the December 5 manuscript in Phal's repository](https://github.com/shubhamphal/arxiv-2612-03131/blob/06787c0e3da4341cdd635bdbe00142d85d8fd697/paper/arxiv_2612_03131.tex#L664-L667).

The two lower bounds and the range $k\le\lfloor\ell/2\rfloor+1$ are due to Low and Kapbasov. The case $k\ge\ell+1$, including [Shah's Question 6.1](https://arxiv.org/pdf/2612.03131v1#page=9), is already treated in [Phal's Theorem 1.1](https://github.com/shubhamphal/arxiv-2612-03131/blob/06787c0e3da4341cdd635bdbe00142d85d8fd697/paper/arxiv_2612_03131.tex#L82-L91). [Fischetti's deposit](https://doi.org/10.5281/zenodo.25270285) already states the octagon midpoint. The [mixed-cut argument](https://github.com/FlareZ123/sniper/blob/45f5eec7cb99ce77184f13448005e822bca3db9c/problems/cycle-pendant-ramsey/im-results/mixed-cut-kopylov-agent80.md) also treats a subrange above the midpoint. See the proof for the precise overlap.

## Proof idea

For $k<\ell$, either the original monochromatic cycle yields a copy or we can change to the opposite color, keeping exactly any chosen half of its vertices. Two changes suffice to put a center on a cycle while keeping its potential leaves off the cycle. At $k=\ell$ the set of exterior vertices is one point too large for this argument. We analyze when inserting a row into an alternating cycle can fail, reserve red neighbors outside a Ramsey subgraph and reroute its monochromatic cycle.

## Formal scope

* [PendantAnswer.from_cycle](../../lean/PendantAnswer.lean) proves that on $3\ell+k-1$ vertices with $1\le k<\ell$, a single monochromatic $2\ell$-cycle forces a monochromatic pendant copy. This includes both color changes and [Jackson's covering lemma](../../lean/PendantSwitch.lean) with its path reversal.
* [PendantAnswer.below_midpoint](../../lean/PendantAnswer.lean) proves the matching upper and lower statements for $k<\ell$ given the classical ordinary even-cycle guarantee on $3\ell-1$ vertices. It uses the same [graph predicate](../../lean/PendantFlip.lean) as [both lower-bound colorings](../../lean/PendantCliques.lean). The ordinary cycle theorem is an explicit hypothesis.
* At and above the midpoint, Lean checks [the deletion count](../../lean/PendantBlue.lean), [the reserve lemma](../../lean/PendantReserve.lean), the strict row lemma and related counting inequalities. The path exceptions, color-degree case split, cycle reroutings and final upper bound are written. In the [regular case](REGULAR.md), [PendantLinks.select_and_link](../../lean/PendantLinks.lean) selects the segments and connectors under the stated path and neighborhood hypotheses. Their derivation from a regular graph and the final cycle assembly are written.

## Reproduction

Run Python 3.11 or newer in this directory.

    python3 -IB verify.py
    python3 -IBO verify.py

The scripts check the row switches, explicit color changes, exceptional configurations, gap patterns and regular constructions. They verify 17,184 witnesses in 40 regular colorings, at both colors and every center for the parameters tested. The finite tests cover selected instances and local lemmas. Neither an enumeration of all colorings at the Ramsey order nor a computational classification is used.
