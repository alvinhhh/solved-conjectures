# A fixed-quota counterexample for the median voter's Shapley value

[Catalogue](../../README.md) · [Proof](PROOF.md) · [Lean theorem](../../lean/FosMedian.lean) · [Example checker](verify.py)

**✅ Fully Lean verified · Unrefereed · 12 December 2026 UTC**

**Answer.** The exponential error estimate in the last sentence of [Filmus, Oren and Soundararajan, *Shapley values in random weighted voting games*, Conjecture 5.3, p. 10](https://www.cs.toronto.edu/~yuvalf/WVG.pdf#page=10) is false. It can fail even when all raw weights lie within one part in 1,024 of each other.

Draw $n=2k$ independent uniform weights from $[1,1+1/1024]$ and divide each by their sum. Let $P_n(q)$ be the expected Shapley value of the voter with the $k$th smallest weight. A voter is pivotal in a uniformly random order when the preceding weight is below $q$ and adding that voter reaches or passes $q$.

Let $x$ be the **raw** lower median and $\mu$ the mean of one raw draw. At rank fraction $p=1/2$, the two conditional means in the conjecture have average $(x+\mu)/2$. The proposed main term is

$$
B_n=\mathbb E\!\left[\frac{2x}{n(x+\mu)}\right].
$$

Every nonempty open subinterval of $(0,1)$ contains a **fixed** quota $q$ for which $n^2(P_n(q)-B_n)$ fails to converge to zero along the even sizes. Thus even constants chosen separately for that quota cannot bound the error by $C\rho^n$ with $0<\rho<1$. Taking the interval $(1/4,3/4)$ keeps the witness away from both endpoints. The proof gives existence in each interval and does not identify a numerical quota.

## Why the estimate fails

In a sample of $2k$ voters the lower median has $k-1$ observations below it and $k$ above. The proposed mixture gives each side probability $1/2$. A small signed error survives averaging over any smooth quota density supported strictly inside $(0,1)$.

For a deterministic electorate write $w$ for the selected voter's weight and $Q$ for the sum of squared weights. When every normalized weight is at most $2/n$, integrating pivotality against such a density $h$ gives $w+w^2-wQ+O_h(n^{-5/2})$. Exact median moments make the expected difference from the proposed main term negative at scale $n^{-2}$. The [proof](PROOF.md) uses left continuity and the Baire category theorem to pass from this averaged obstruction to failure at a single quota held fixed as $n$ grows.

## Which statement this answers

The [November 19, 2016 manuscript](https://yuvalfilmus.cs.technion.ac.il/Papers/WVG.pdf#page=10), listed as a [manuscript by Filmus](https://yuvalfilmus.cs.technion.ac.il/publications/papers/?id=969), explicitly adds exponential decay to the displayed estimate. The counterexample addresses that additional assertion. It leaves the displayed $o(1)$ term and Conjecture 5.4 untouched.

[The January arXiv version, Conjecture 3](https://arxiv.org/pdf/1601.06223#page=18), and [a longer version, Conjecture 8.3](https://www.cs.toronto.edu/~yuvalf/wvg-iid.pdf#page=22), display the weaker $o(1/n)$ error, which is compatible with this result. Their printed upper quota endpoint $1-Kn^{1/3}$ makes the interval eventually empty for fixed $K>0$. The counterexample uses the fixed interior range of the November manuscript.

[Zick, §3](https://ijcai.org/proceedings/2013/0071.pdf#page=3) discusses exact averaging over the full set of integer quotas. Localizing the average inside the quota interval reveals the second-order correction here. [Neyman's approximation theorem, as stated by Kurz in Theorem 1.1](https://epub.uni-bayreuth.de/id/eprint/3568/1/approximating_power.pdf#page=2), controls convergence of the power vector to the weight vector. [Boratyn et al.](https://arxiv.org/pdf/1905.04261) study ranked weights sampled from the uniform simplex. Neither comparison supplies exponential accuracy for the conditional-mean formula in this example.

Searches through December 12, 2026 UTC covered the manuscript versions, citing works, preprints, public repositories and mathematical forums. We found no earlier disproof of the exponential assertion. Some citation lists were inaccessible, so priority remains unconfirmed.

## Verification

[FosMedian](../../lean/FosMedian.lean) combines the distribution hypotheses and the fixed-quota conclusion in `Fos.median_failure`. [FosDensity](../../lean/FosDensity.lean) identifies the raw law and its density and proves the exponential envelope. [FosCube](../../lean/FosCube.lean) uses the product of uniform probability measures. [FosGame](../../lean/FosGame.lean) normalizes each sample, and [FosSample](../../lean/FosSample.lean) relates the order to its rank. [FosAnswer](../../lean/FosAnswer.lean) expresses power through uniformly ordered labelled voters and the prediction through the two conditional integrals of [FosLaw](../../lean/FosLaw.lean).

All 31 modules passed strict compilation and kernel replay with Lean 4.35.0. The 100 audited declarations use only propositional extensionality, classical choice and quotient soundness. With [pinned dependencies](../../lean/README.md) installed, run from the repository root

    (cd lean && lake env python3 -B check.py FosMedian)
    python3 -B results/median-voter/verify.py

The optional Python checker compares exact permutation counts with independent predecessor calculations and checks finite quota integrals, rank moments and bias estimates. The continuous sampling law and asymptotic conclusion are proved in Lean.

AI systems derived and formalized the counterexample and checked the finite calculations.
