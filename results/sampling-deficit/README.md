# Sampling without replacement and the sample standard deviation

**🟢 Partial Lean with computer-assisted proof · Unrefereed · 27 December 2026 UTC**

**The correction proposed by Bardenet and Maillard fails even when the sample omits just one observation.** For every population size and sample size, the optimal correction can be computed by counting samples whose values are all equal.

Draw a uniform subset of \(n\) labels from \(N\) values in \([0,1]\), where \(1\le n<N\). Let \(\sigma\) and \(s_n\) be the population and sample standard deviations, each centered at its own mean with divisors \(N\) and \(n\), respectively. We seek the least \(C(N,n)\) such that, for every population and \(0<\delta<1\),
\[
 \Pr\!\left\{\sigma-s_n\ge C(N,n)\sqrt{\frac{\log(3/\delta)}{2n}}\right\}\le\delta.
\]

[Counterexample and sampling-fraction bound](PROOF.md) · [Exact finite theorem](sharp/proof.md) · [Formal scope](FORMAL.md) · [Sources](sources.md)

## One omitted observation

[Remark 4.2](https://arxiv.org/pdf/1309.4029v2#page=20) proposes \(2\sqrt{\rho_n}\), which equals \(2/\sqrt n\) when \(N=n+1\) and \(n\ge9\). Take one 1 and \(n\) zeros. With probability \(1/N\) the sample misses the 1, so \(s_n=0\) while \(\sigma=\sqrt n/N\). At \(\delta=15/(16N)\) the proposed radius is strictly smaller than this gap. For nine draws from ten values, the failure probability is at least \(1/10>3/32\).

[SamplingDeficit.lean](../../lean/SamplingDeficit.lean) proves this counterexample for every \(n\ge9\). The published Lemma 4.1 and Theorem 4.3 are unaffected. The replacement bounds and the classification of extremizers below are outside Lean.

## Optimal correction

For \(1\le i\le\min(\lfloor N/2\rfloor,N-n)\), let \(P_i\) be the probability of a constant sample from \(i\) ones and \(N-i\) zeros. Then
\[
 P_i=\frac{\binom{i}{n}+\binom{N-i}{n}}{\binom{N}{n}},
 \qquad
 C(N,n)^2=\max_i\frac{2n\,i(N-i)}{N^2\log(3/P_i)}.
\]
The [proof](sharp/proof.md) shows that these maximizing binary populations are the only extremizers up to permutation and reflection. For \(n\ge2\), equality in the probability bound occurs exactly at their respective \(\delta=P_i\). For \(n=1\), balanced binary populations give the optimum as \(\delta\) approaches 1 from below.

If the multiplier may depend only on the sampling fraction \(f=n/N\), the best choice is \(B(f)=\sqrt{2f/\log(1/(1-f))}\). For every \(n\ge10{,}000\), the [ratio \(C(N,n)/B(f)\)](finite.md) is smallest uniquely at \(N=n+1\). The proof gives a sufficient cutoff and does not establish the least one. With [two omissions](two.md), the maximizing number of outliers changes from one to two between \(N=13\) and \(N=14\).

## Reproduction

Run from this directory with Python 3 and the standard library.

~~~sh
python3 -IB verify.py
python3 -IB sharp/check.py
python3 -IB sharp/positive.py
~~~

Each command gives the same output with `-IBO`. The [first check](verify.py) tests examples, small populations and transition inequalities. Compare its output with the [recorded results](results.md). The finite theorem uses [exact enumeration and interval bounds](sharp/check.py) and the [positive-product calculation](sharp/positive.py) for [larger samples](sharp/positive.md). Their [combined output](sharp/results.md) lists the finite comparisons and subdivisions.
