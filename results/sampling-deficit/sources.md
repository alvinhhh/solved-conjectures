# Sources and scope of the literature search

Checked 27 December 2026 UTC. The [main proof](PROOF.md) treats the conjectured variance correction. No prior answer was identified in the searches below. This is a bounded search and carries no priority claim.

## Explicit question

Rémi Bardenet and Odalric-Ambrym Maillard, [Concentration inequalities for sampling without replacement](https://doi.org/10.3150/14-BEJ605), Bernoulli 21(3) (2015), 1361–1385. Bibliographic details checked against [Crossref](https://api.crossref.org/works/10.3150/14-BEJ605). The [journal PDF](https://projecteuclid.org/journals/bernoulli/volume-21/issue-3/Concentration-inequalities-for-sampling-without-replacement/10.3150/14-BEJ605.pdf#page=20) and [arXiv v2 PDF](https://arxiv.org/pdf/1309.4029v2#page=20) both present the question in Remark 4.2.

- Corollary 2.5 defines the piecewise factor \(\rho_n\). Equation (26) uses divisor \(n\) and the sample mean, and the population variance uses divisor \(N\).
- Lemma 4.1 is a one-sided upper confidence bound for population standard deviation with multiplier \(1+\sqrt{1+\rho_n}\) and square-root term \(\sqrt{\log(3/\delta)/(2n)}\). Remark 4.2 proposes \(\sqrt{4\rho_n}\) as the multiplier. Section 5 restates the proposed factor as \(2\sqrt{\rho_n}\). These two locations disambiguate the radical. The counterexample has positive range and strict inequalities.
- The same proposal appears on slide 14 of Maillard's [Subsampling, Concentration and Multi-armed bandits](https://old.cimi.univ-toulouse.fr/sites/default/files/atoms/files/slides_maillard.pdf#page=15). The published lemma and the empirical Bernstein–Serfling theorem for the mean are separate from the conjecture. The proof here is specific to the standard deviation.

## Search for prior answers

- Searched the web for the author names, the title and DOI, paired with combinations of “Remark 4.2”, “conjecture”, “variance”, “counterexample”, “erratum”, “Bernstein-Serfling”, “sample standard deviation”, “finite population correction” and “lower tail”. Also checked targeted searches for arXiv, Zenodo and mathematical question sites, and [Maillard's article page](https://odalricambrymmaillard.wordpress.com/2014/09/28/concentration-inequalities-for-sampling-without-replacement/).
- The public [DataCite REST API](https://api.datacite.org/dois) was queried for 12 combinations. No query had more than eight results. The author pair with “conjecture” or “counterexample” gave zero each. “Bardenet” with “Serfling” gave the source paper alone. The sampling-without-replacement title search restricted to concentration or variance gave eight records.
- The journal DOI and arXiv DOI resolved to the same [OpenAlex work](https://openalex.org/W2163855617). Of 273 indexed citing works, 29 matched the targeted title search for variance, concentration, without replacement, Serfling, finite population(s) or empirical Bernstein. The search used the [citing works endpoint](https://api.openalex.org/works?filter=cites:W2163855617).
- Metadata searches can miss a remark buried in a paper. The title screen and selected full-text searches below are not a review of all 273 works. In particular, a zero from DataCite is a metadata result only.

## Closest related work screened

- [Sambale and Sinulis](https://arxiv.org/abs/2010.16289) study functional inequalities and concentration on the multislice. [Concentration bounds for sampling without replacement and Hoeffding statistics](https://arxiv.org/abs/2301.03096) concerns empirical process suprema and Hoeffding statistics. [The majorization approach](https://arxiv.org/abs/2503.20473) treats sums. The first of these papers requires a separate comparison below.
- Sample variance can be expressed via a pair kernel. The related [Hoeffding–Serfling paper](https://doi.org/10.1007/s10959-022-01169-x) studies U-statistic deviations. [Ai, Chen, Kuželka and Wang](https://arxiv.org/pdf/2611.10551) compare the moment generating function of a U-statistic to that of one kernel evaluation with effective sample size \(n/k\). The comparison here iterates the exact change in the residual sum of squares under deletion and retains the unsampled fraction in the exponent.
- Checked the texts of [Confidence sequences for sampling without replacement](https://arxiv.org/pdf/2006.04347), [Tighter Confidence Intervals under Without Replacement Sampling via Empirical Rate Functions](https://arxiv.org/pdf/2603.14423), [Nonasymptotic confidence intervals for finite population means using spacings](https://arxiv.org/pdf/2612.27913), and the above [U-statistics paper](https://arxiv.org/pdf/2611.10551) for “conjecture”. The only hits were unrelated uses in the spacings paper. The mean interval papers target inference on the population mean.

- Wentao Meng, [A finite-population correction for sampling without replacement](https://hexagonmath.org/pdf/2612.02284v1), 15 December 2026, bounds the variance and exponential moments of a **sum** under product weights. Its uniform-sampling application concerns a sample mean. The statistic here is the random standard deviation centered at the sample's own mean.

## Comparison with two concentration claims

One population tests both claims. Take \(N=256,\ n=N-1\) and one 1 among zeros. With probability \(1/N\) the sample standard deviation vanishes, although \(\sigma^2=(N-1)/N^2\).

* The first display under “Empirical Variance” in [Li, Zhu and Liu’s NeurIPS poster](https://neurips.cc/media/PosterPDFs/NeurIPS%202026/155488.png) uses the sample divisor \(m-1\). Set \(m=n,\ u=1,\ b_2-b_1=1,\ \delta=1/(2N)\). When the 1 is missed, the squared upper bound on \(\sigma\) is
  \[
    \frac{N-1}{N^2}\frac{8\log(2N)}{N-2}<\sigma^2
  \]
  since \(\log 512<7\). Failure has probability at least \(1/N>\delta\). This comparison concerns that poster display. We have not verified the corresponding text of the conference paper.
* [Sambale and Sinulis, Corollary 6](https://d-nb.info/124962410X/34#page=9) ([preprint Corollary 1.11](https://arxiv.org/pdf/2010.16289#page=7)) state a two-sided concentration inequality about a median. The function \(s_n(x)=\|x-\bar x\mathbf 1\|_2/\sqrt n\) is convex, symmetric and \(1/\sqrt n\)-Lipschitz by orthogonal projection. Its unique median is \(d=\sqrt{n-1}/n\). At \(t=d\), the probability of absolute deviation at least \(t\) is \(1/N\). The displayed bound is
  \[
    2e\exp\!\left(-\frac{N(n-1)}{16n}\right)<2e^{-14}<1/N .
  \]
  This calculation uses the Lipschitz constant of the function itself. It also works with \(t\) just below \(d\).

The sparse population also appears in [Rodríguez, p. 2](https://arxiv.org/pdf/2612.27913#page=2), concerning mean inference at small sampling fractions. The point here is the effect on lower tails of the sample standard deviation close to a census.

## The logarithmic scale in related work

[Ai, Chen, Kuželka and Wang, Theorem 1 and Remark 2](https://arxiv.org/pdf/2611.10551#page=3) prove a moment comparison with effective size \(n/k\) for order-\(k\) U-statistics and propose the sharper \(\log(N/(N-n))/\log(N/(N-k))\). Taking \(g(i,j)=(x_i-x_j)^2\) on the unit interval, the sample and population pair averages are \(2ns_n^2/(n-1)\) and \(2N\sigma^2/(N-1)\). Their proposed size for \(k=2\) is asymptotic to \(NL/2\), accounting for the scale \(NL\) after the factor of two. A logarithmic scale was thus already anticipated.

Here is a related deduction from [Chao and Yu, equation (4.1)](https://arxiv.org/pdf/2307.15379#page=10). For \(2\le n<N\), condition on a positive-probability subset event \(A\) and order the sampled indices uniformly. Let \(h_i\) be their successive conditional entropies in nats, \(M_i=N-i+1,\ a_i=\log M_i-h_i\). Their inequality \(e^{h_i}\ge 1+e^{h_{i+1}}\) makes \(d_i=M_i-e^{h_i}\) nondecreasing. So \(M_i a_i=-M_i\log(1-d_i/M_i)\) is nondecreasing by the power series. Comparing averages with weights \(1/M_i\) gives, with \(H_j=\sum_{i=1}^j 1/i,\ r=N-n\),
\[
 -\log\Pr(A)=\sum_{i=1}^n a_i
 \ge \frac{H_N-H_r}{1/N+1/(N-1)}(a_1+a_2).
\]
The last pair of deficits sums to the relative entropy of the ordered pair against a uniform distinct pair. Send a pair to a bit with success probability \(g(i,j)\). By data processing, \(a_1+a_2\ge D(u\|v)\ge(\sqrt v-\sqrt u)^2\) for Bernoulli relative entropy, \(u=E[2ns_n^2/(n-1)\mid A]\) and \(v=2N\sigma^2/(N-1)\). The second inequality follows from the squared Hellinger bound, or by applying \(-\log z\ge 1-z\) to square roots of likelihood ratios. For \(A=\{\sigma-s_n\ge t\},\ 0\le t\le\sigma\), this yields
\[
 \Pr(A)\le
 \exp\!\left[-\frac{2N^2}{2N-1}(H_N-H_r)
 \left(t-\left[\sqrt{\frac{n(N-1)}{N(n-1)}}-1\right](\sigma-t)\right)_+^2\right].
\]
Since \(0\le L-(H_N-H_r)\le 1/r\) and the threshold shift is at most \(q/(4(n-1))\), this recovers the leading near-census upper scale even when \(r\) stays bounded. The deduction is ours. Chao and Yu treat shadow bounds. The deletion argument in the [main proof](PROOF.md) gives an unshifted finite inequality with the full logarithm and a sharp universal prefactor.
