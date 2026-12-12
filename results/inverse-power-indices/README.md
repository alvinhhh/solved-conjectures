# Approximating a three-to-one power split

[Catalogue](../../README.md) · [Proof](PROOF.md) · [Lean theorems](../../lean/InversePower.lean) · [Exact checker](verify.py)

**✅ Fully Lean verified · Unrefereed**

No simple game on $n\ge2$ voters can approximate the power vector $(3/4,1/4,0,\ldots,0)$ arbitrarily closely. With error measured by the sum of absolute deviations, both conjectured lower bounds hold for every ordered pair of designated voters.

* **Shapley–Shubik.** The error is at least $1/3$. A quota of $3$ with weights $(2,1,1)$ attains the bound.
* **Normalized Banzhaf.** The error is at least $k_m/l_m$ for $m=\lceil n/2\rceil$, with the [recurrence in the proof](PROOF.md#the-recurrence-and-the-two-voter-case). The first four values are $1/2,2/5,15/38,30/79$. They stay above $14/37$ and converge to it.

Both proofs fix the two distinguished voters and study the four resulting games. For Shapley–Shubik, a differential inequality limits how two moments of the winning probability can vary together. For Banzhaf, a bound on edges of the Boolean cube controls the power of the other voters. Rounding to integer swing counts recovers the dependence on the number of voters.

## Questions and prior work

This proves [Sascha Kurz, *On the inverse power index problem*, Conjecture 1, p. 5](https://arxiv.org/pdf/1211.6353v1#page=5) and thus [*Ready for the design of voting rules?*, Conjecture 13, p. 6](https://arxiv.org/pdf/1405.0823v1#page=6). The preprints date from 2012 and 2014. The latter statement appears as Conjecture 6 in the [2015 author manuscript](https://www.researchgate.net/publication/262992098_Ready_for_the_Design_of_Voting_Rules). The separate questions about approximating **arbitrary** targets remain outside this result.

The 2012 paper provides finite computations. [Kurz’s later argument following Corollary 4.22](https://arxiv.org/pdf/1402.0988) gives $1/8$ for normalized Banzhaf when $n\ge3$. Our proof includes the needed dyadic versions of Boros’s midpoint inequality and classical cube edge isoperimetry, with references. Searches on 12 December 2026 located no earlier general proof of these two conjectured bounds. Coverage of citation databases and public repositories was incomplete, so priority remains unconfirmed.

## Reading the numerical tables

We use the displayed recurrence. Table 4 starts its column labels at $2$ although the entries start at $m=1$. Its third fraction reads $15/18$, whereas the recurrence and decimal give $15/38$.

The printed value $0.3783563$ in [Tables 11 and 12](https://arxiv.org/pdf/1211.6353v1#page=12) would fall below $14/37$. The fifteen-voter example in Table 12 has quota $466$ and weights $(367,99,99,99,70,29,29,12,12,5,5,2,2,1,1)$. For each $i$, summing coefficients of $\prod_{j\ne i}(1+x^{w_j})$ in degrees $466-w_i$ through $465$ gives the swing count. In order these are

$$
(15155,1229,1229,1229,819,205,205,51,51,13,13,3,3,1,1).
$$

The sum is $20207$. The error is $7646/20207\approx0.3783837284$, exactly the recurrence value. Adding the listed zero-weight voter doubles the old counts and leaves the normalized vector unchanged apart from its extra zero.

## Verification

[InversePower.lean](../../lean/InversePower.lean) proves both lower bounds for arbitrary finite labelled simple games. [IVInterpret.lean](../../lean/IVInterpret.lean) connects the proof to uniform permutations and normalized counts of pivotal coalitions. [IVRatio.lean](../../lean/IVRatio.lean) implements the integer recurrence. Lean 4.35.0 compiled and replayed 27 modules. The 117 named declarations audited use only subsets of `propext`, `Classical.choice` and `Quot.sound`. The equality example, strict comparison with $14/37$ and table corrections above are supplementary calculations in the text.

From the repository root, use the [pinned checker](../../lean/README.md).

```sh
(cd lean && lake env python3 -B check.py InversePower)
python3 -B results/inverse-power-indices/verify.py
```

The independent Python checker enumerates all 7,767 labelled simple games with two through five voters. It computes swings and compares direct permutation counts with the factorial formula. The general proof uses no enumeration cutoff.
