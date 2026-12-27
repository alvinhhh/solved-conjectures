# A sharp sampling-fraction correction for downward errors of the sample standard deviation

**The result.** The proposed finite-population improvement for the standard deviation fails even when one index is omitted. A random deletion argument gives an optimal replacement as a function of sampling fraction. The [finite bounds](finite.md) identify the largest relative error of this approximation for large sample sizes and give an exact formula for one omission. The [two-omission formula](two.md) has a change of extremizer between populations of size 13 and 14. The [exact finite theorem](sharp/proof.md) determines the optimal multiplier and all extremizers for every \(1\le n<N\). See [sources and related work](sources.md).

## The question and a counterexample

Sample a uniform subset of \(n\) indices from \(N\) fixed real numbers in an interval of length \(R>0\), where \(1\le n<N\). Write \(\sigma\) and \(s_n\) for the population and sample standard deviations with divisors \(N\) and \(n\), respectively, each centered at its own mean. Put
\[
 f=n/N,\qquad q=1-f,\qquad L=\log(1/q),\qquad
 \rho_n=\begin{cases}
 q+1/N & n\le N/2,\\
 q(1+1/n)& n>N/2 .
 \end{cases}
\]

In [Bardenet and Maillard, Remark 4.2 and Section 5](https://arxiv.org/pdf/1309.4029#page=20), the proposed improvement to Lemma 4.1 is, for \(0<\delta<1\),
\[
 \Pr\left\{\sigma-s_n\ge R\sqrt{\frac{2\rho_n\log(3/\delta)}{n}}\right\}
 \le\delta. \tag{BM}
\]
The conjecture is false. The published lemma uses a larger radius and is unaffected.

In fact every \(N\ge10\) fails for \(n=N-1\). Take one 1 and \(n\) zeros and put \(\delta=15/(16N)\). Omitting the 1 has probability \(1/N>\delta\) and gives \(s_n=0\), while \(\sigma^2=n/N^2\) and \(\rho_n=1/n\). We have
\[
 \log(3/\delta)=\log 32+\log(N/10)
 <7/2+N/10-1 \le (N-3)/2 < (N-1)^3/(2N^2).
\]
For the strict logarithmic bound, \(e>27/10\) by its power series and \((27/10)^7>32^2\). Hence the proposed squared radius \(2\log(3/\delta)/n^2\) is smaller than the population variance. At \(N=10\) this reads \(1/10>3/32\).

For another example take fifteen zeros and one 1, \(n=15\), \(\delta=1/32\). Then \(\rho_n=1/15\) and \(\sigma^2=15/256\). With probability \(1/16\) the sample misses the 1 and \(s_n=0\). The squared radius is
\[
 \frac{2\log 96}{225}<\frac{10}{225}<\frac{15}{256},
\]
where \(\sum_{j=0}^{6}5^j/j!>96\). This is a strict violation. One can take distinct values by replacing the zeros with \(i/10000\), \(0\le i\le14\). The population variance is at least \(15(1-14/10000)^2/256\) by the pairwise formula, and on missing the 1 the sample standard deviation is at most \(14/10000\). The gap still exceeds \(0.22\).

## Replacement theorem

For every \(t>0\),
\[
 \boxed{\Pr\{\sigma-s_n\ge Rt\}\le \sqrt{2}\exp(-NLt^2).} \tag{1}
\]
The exponent \(L\) is best possible at each fixed rational sampling fraction \(f\in(0,1)\) when the prefactor is any finite constant independent of \(N,t\). With this exponent the prefactor \(\sqrt{2}\) is optimal uniformly over all permitted sample sizes, including \(n=1\).

Equivalently, retaining the paper's factor \(\sqrt{\log(3/\delta)/(2n)}\), the smallest valid multiplier depending only on the sampling fraction is
\[
                   \sqrt{\frac{2f}{\log(1/(1-f))}}. \tag{2}
\]
The confidence guarantee also holds with \(3\) reduced to \(\sqrt2\) in the logarithm. The optimality in (2) concerns a bound required to hold for all sizes at a fixed fraction and all confidence levels.

### Proof by random deletion

Normalize to \([0,1]\). Starting with the population, delete a uniformly chosen remaining index at each step. At size \(k\), the remaining set is a uniform \(k\)-subset. Write \(W_k=\sum_i(x_i-\bar x_k)^2=k s_k^2\) on this set. Given the set, let \(w=W_k\). If the deleted value is \(x\), expansion around the new mean gives
\[
 D=W_k-W_{k-1}=\frac{k}{k-1}(x-\bar x_k)^2,\qquad
 \mathbb E[D\mid\text{set}]=\frac{w}{k-1}.
\]
Since \(|x-\bar x_k|\le(k-1)/k\), we have \(0\le D\le \min(1,w)\). In fact \(D\le(k-1)/k\le (N-1)/N\), which we will use for a finite-size improvement.

For \(z>0\) and \(a=1/(k-1)\), we claim
\[
 \mathbb E[z^{W_{k-1}}\mid\text{set}]
 \le \big(a+(1-a)z\big)^w. \tag{3}
\]
For \(w\ge1\), convexity of \(d\mapsto z^{-d}\) on \([0,1]\) bounds the conditional expectation of \(z^{-D}\) by \(1+aw(z^{-1}-1)\), at most \((1-a+az^{-1})^w\) by the tangent inequality for the convex power \(u^w\) at 1. For \(0<w<1\), use the chord on \([0,w]\) instead. The expectation is at most \(1-a+az^{-w}\le(1-a+az^{-1})^w\) by concavity of \(u^w\). Multiplying by \(z^w\) gives (3), and \(w=0\) is immediate.

Each affine map in (3) fixes 1. Iterating from \(k=n+1\) to \(N\), the slopes multiply to \(p=(n-1)/(N-1)\), so iterated conditioning yields
\[
 \mathbb E z^{W_n}\le (1-p+pz)^{W_N}. \tag{4}
\]
The exponent \(W_N=N\sigma^2\) need not be integral.

### From (4) to a lower tail

Suppose \(n\ge2\) and \(W_N>0\). For \(0\le x\le p\), Markov's inequality with \(0<z\le1\) gives
\[
 \Pr\{W_n\le x W_N\}\le e^{-W_N H(x,p)},\quad
 H(x,p)=x\log\frac{x}{p}+(1-x)\log\frac{1-x}{1-p}.
\]
Indeed choose \(z=x(1-p)/(p(1-x))\), taking a limit at zero. For \(0\le x\le p\),
\[
 H(x,p)\ge \log(1/(1-p))\,(1-\sqrt{x/p})^2. \tag{5}
\]
To see this, integrate the second derivative in \(x\) using \(H(p,p)=H_x(p,p)=0\). With \(b=\sqrt p\), \(c=\sqrt x<b\) and \(r=c+v(b-c)\),
\[
 \frac{H(x,p)}{(b-c)^2}
 =\frac{1}{(b-c)^2}\int_x^p\frac{u-x}{u(1-u)}\,du
 =\int_0^1\frac{2v(1+c/r)}{1-r^2}\,dv
 \ge\int_0^1\frac{2v}{1-pv^2}\,dv
 =\frac{\log(1/(1-p))}{p}.
\]
Here \(u=r^2\), \(r\ge vb\), and endpoint values follow by continuity.

To relate the effective fraction \(p\) to the sampling fraction \(f\), put \(d=\log(N/(N-1))\). For \(0\le x\le p\),
\[
 H(x,p)=H(x,f)-d+x\log(n/(n-1))\ \ge H(x,f)-d.
\]
For \(p<x\le f\) we can use the trivial probability bound one, since \(H(x,f)\le H(p,f)\le d\) by monotonicity on \([0,f]\). Thus on the entire interval \(0\le x\le f\),
\[
 \Pr\{W_n\le xW_N\}\le\exp\{-W_N[H(x,f)-d]\}.
\]
For \(0<t\le\sigma\), the event in (1) is exactly \(W_n\le xW_N\) with \(x=f(1-t/\sigma)^2\). Apply (5) at parameter \(f\). Since \(\sigma^2\le 1/4\) by centering at \(1/2\), we obtain
\[
 \Pr\{\sigma-s_n\ge t\}\le\exp(-NLt^2+Nd/4).
\]
If \(n=1\) the same bound follows from \(L=d\) and \(t\le1/2\). When \(t>\sigma\) the event is empty, including the case \(\sigma=0\). Finally \(Nd/4\le(\log2)/2\), since \(N\log(N/(N-1))\) decreases on \([2,\infty)\) by differentiation. This proves (1) after restoring the range.

**Finite-size improvement.** Put \(\gamma=(N-1)/N\). In (3) and (4) replace each \(W_k\) by \(W_k/\gamma\) throughout. The normalized decrement has exactly the same conditional-mean rule and is bounded by one and by the current normalized sum. The same reasoning gives, for every \(t>0\),
\[
 \Pr\{\sigma-s_n\ge Rt\}
 \le\exp\big((-NLt^2+Nd/4)/\gamma\big)
 \le 2\exp(-NLt^2/\gamma).
\]
Indeed \(\gamma\ge1/2\). Thus, if the 3 in the original logarithm is retained, one can multiply (2) by \(\sqrt{\gamma}\) at size \(N\). This does not alter the optimum when the multiplier must depend on \(f\) alone.

### Sharpness and the precise sampling-fraction threshold

For \(N=2,n=1\) and values 0 and 1, the event at \(t=1/2\) has probability 1 and (1) is equality.

For any fixed rational \(f\in(0,1)\), take \(N\) through multiples of its denominator with \(n=fN\). Use \(K=\lfloor\sqrt N\rfloor\) ones and \(N-K\) zeros. With \(t=\sigma=\sqrt{(K/N)(1-K/N)}\), missing all ones suffices. Its probability \(P_0\) satisfies
\[
 P_0=\frac{\binom{N-n}{K}}{\binom{N}{K}}
 =\prod_{j=0}^{K-1}\frac{q-j/N}{1-j/N},\qquad
 \frac{-\log P_0}{Nt^2}\longrightarrow L .
\]
Indeed, the factors tend uniformly to \(q>0\), while \(Nt^2/K\to1\). Since \(Nt^2\to\infty\), no larger exponent is possible with a fixed finite prefactor. Equivalently, put \(\delta=P_0/2\). A multiplier \(c(f)\) in the paper's form must satisfy \(c(f)^2>2n\sigma^2/\log(6/P_0)\) for these examples. The right side tends to \(2f/L\), proving (2) together with (1).

Consequently (BM) holds at every size with fraction \(f\) if
\[
                         f\le 2(1-f)\log(1/(1-f)),
\]
because \(\rho_n\ge q\). Above that threshold, the same \(K\)-outlier examples with \(\delta=P_0/2\) violate (BM) for all sufficiently large compatible sizes, since \(4\rho_n\to4q<2f/L\). The nonzero threshold lies between 0.71533 and 0.71534 (certified in the check below) and is unique. Setting \(u=L>0\) gives \(e^u-1=2u\), with a unique positive solution by strict convexity. This is a classification across all sizes at a given fraction. It makes no assertion that every individual size above the threshold fails.

## Independent check

Run `python3 -IB verify.py` or `python3 -IBO verify.py` in this directory. The script computes variances by pairwise differences and enumerates subsets directly. It verifies the ten-point example, both 16-point counterexamples, a fixed-fraction violation at \(n/N=3/4\), and (1) at every positive jump threshold for populations on \(\{0,1/2,1\}\) containing both endpoints with \(2\le N\le8\). It uses rational bounds for logarithms and square roots. It also verifies the finite-size bound on this grid and the one- and two-omission transition inequalities through population size 1,000. [Expected output](results.md) is included.
