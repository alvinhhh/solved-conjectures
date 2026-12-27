# Exact finite constants for the lower tail of the sample standard deviation

The standard-deviation question in [Bardenet and Maillard, Remark 4.2](https://arxiv.org/pdf/1309.4029v2#page=20) leads to an optimization over all real populations and confidence levels. For each pair of sizes it reduces to a minimum over at most \(\lfloor N/2\rfloor\) integers. This theorem strengthens the counterexample to the proposed correction. Its proof includes certified finite inequalities and rectangle subdivisions with rational arithmetic.

Draw a uniform \(n\)-subset of the labelled indices of \(N\) fixed numbers in \([0,1]\), with \(2\le n<N\). Let \(\sigma,s_S\) be the population and sample standard deviations (SD) with divisors \(N,n\), and \(s_k\) the \(k\)-th smallest sample SD. The target is the least \(C(N,n)\) such that for all populations and \(0<\delta<1\),
\[
 \Pr\{\sigma-s_S\ge C(N,n)\sqrt{\log(3/\delta)/(2n)}\}\le\delta.
\]
Only positive multipliers are possible, since nonpositive ones fail for constant populations. With \(M=\binom Nn\) this equals the maximum of \((\sigma-s_k)\sqrt{2n/\log(3M/k)}\) over populations and ranks. The maximum exists by continuity on the compact population cube. Indeed a failure has a tail of size \(k>\delta M\), and a strict excess over a proposed multiplier at rank \(k\) gives a failure for \(\delta\) just below \(k/M\). Put
\[
 P_i=\frac{\binom in+\binom{N-i}n}{M},\qquad
 D=\min_{1\le i\le\min(\lfloor N/2\rfloor,N-n)}
      \frac{N^2}{i(N-i)}\log\frac3{P_i}.
\]
Binomial coefficients vanish when the top argument is smaller than the bottom.

**Result.** The exact multiplier is
\[
                      \boxed{C(N,n)=\sqrt{2n/D}}
\]

for every \(2\le n<N\). The populations attaining the rank maximum consist of \(i\) ones and \(N-i\) zeros, up to permutations and interchanging zeros and ones, where \(i\) is any minimizer in \(D\). The rank is exactly the last zero sample SD, \(k=MP_i\). For the tail statement, equality occurs for these populations at \(\delta=P_i\) and only there. For a fixed interval of positive length multiply the threshold by that length.

For completeness, at \(n=1<N\) every sample has SD zero. The largest population variance is \(\lfloor N^2/4\rfloor/N^2\), attained by balanced binary populations. This follows from strict convexity of the variance in each individual coordinate, followed by maximizing \(i(N-i)\). Thus the same formula for \(C\) holds, with \(P_i=1\). In this case \(\delta\) approaches 1 from below and there is no equality in the tail statement.

The proof starts with a weighted Euclidean norm comparison. It leaves a product of two counts from disjoint sets. Section 2 settles product zero, Section 3 treats high sampling fractions, and Sections 4–6 cover the other sizes. Section 7 gives all equality cases.

## 1. A finite upper bound for every size

Fix two disjoint groups of sizes \(a,b\), where \(1\le a\le b\), \(a+b\le N\). Let \(A,B\) be their counts in the sample and put \(t=\sqrt{ab}/N\). Form the multiset
\[
 m=ij\quad\text{with multiplicity}\quad
 \binom ai\binom bj\binom{N-a-b}{n-i-j}
\]
over feasible counts. Let \(W_k\) be the sum of the \(k\) smallest entries. A universal upper bound is
\[
 C(N,n)\le\sqrt{2n}
   \max_{a,b,k}\frac{t-\sqrt{W_k/k}/n}{\sqrt{\log(3M/k)}}. \tag{1}
\]
It suffices to check \(k\) at the **ends of ties** for the product. The diagonal case \(a+b=N\) with \(W_k=0\) supplies the desired lower bound \(\sqrt{2n/D}\) for the actual problem by taking two values 0 and 1.

To prove (1), sort the population, and let \(d_i=x_{i+1}-x_i\). The pairwise variance formula, expanded in the gaps, gives
\[
 \sigma^2=\sum_{i,j=1}^{N-1}d_i d_j
       \frac{\min(i,j)(N-\max(i,j))}{N^2}.
\]
The sample formula has the same weights and the corresponding factors are \(AB/n^2\), for the first \(\min(i,j)\) and last \(N-\max(i,j)\) indices. Exchange the groups if necessary. For a family \(F\) of \(k\) samples write \(p=k/M\) and \(s=\sqrt{\mathbb E_F AB}/n\) for each pair of groups, using uniform conditional expectation. The population SD and the root mean square sample SD over \(F\) are thus weighted Euclidean norms of the arrays \(t\) and \(s\). The total weight is \((\sum_i d_i)^2\le1\). If every coordinate obeys \(t\le s+T\) for the same \(T\ge0\), the norm triangle inequality gives
\[
             \sigma\le \sqrt{\mathbb E_F s_S^2}+T.
\]
Take the \(k\) samples of smallest SD and use \(\mathbb E_F AB\ge W_k/k\). The largest coordinate deficit with these separate product minima is positive since
\[
 \frac{W_k}{kn^2}\le\frac{\mathbb E AB}{n^2}
 =t^2\frac{N(n-1)}{n(N-1)}<t^2 .
\]

Between successive ends of ties, with \(z=\log k\), the interpolated \(W_k/k\) is \(m-c e^{-z}\) for \(c\ge0\). Hence
\[
 \sqrt{W_k/k}/n+\sqrt{\log(3M/k)/D}
\]
is concave in \(z\). Its minimum lies at an endpoint. The first block has constant average and only its right endpoint matters. The same argument works for any positive candidate rate in place of \(D\).

It remains to prove, for every such family \(F\),
\[
                 D(t-s)_+^2\le\log(3/p). \tag{2}
\]
Then (1) is at most \(\sqrt{2n/D}\), matching the binary lower bound.

## 2. The zero product inequality for all sizes

Write \(p_0=\Pr(AB=0)\). We claim
\[
                      p_0\le 3e^{-Dt^2}. \tag{3}
\]
If \(u=N-a<n\), both groups must be hit. Otherwise put \(v=a\), \(P=\binom un\), \(R=\binom vn\). For \(u=v\) the claim is immediate. For \(u>v\), use the scalar inequality
\[
  \frac{u}{u-v}\frac{P-R}{P+R}
               \le \log\frac{3M}{P+R}. \tag{4}
\]
Indeed, discrete convexity of the binomial coefficient in its top argument gives
\[
 p_0\le\frac{P+\binom{N-b}n}{M}
   \le\frac{P+R}{M}\left(1+\frac{u-b}{u-v}\frac{P-R}{P+R}\right).
\]
Taking logs and using (4) yields
\(\log(3/p_0)\ge (b/u)\log(3M/(P+R))\ge Dab/N^2\).

Let \(d=u-v>0\), \(w=(v-n+1)_+\), and \(f(j)=\binom{j}{n-1}\). Discrete convexity and monotonicity give
\[
 \frac{P-R}{d}=\frac1d\sum_{j=v}^{u-1}f(j)
 \le\frac{f(v)+f(u-1)}2
 \le\frac{w f(v)+u f(u-1)}{w+u}=\frac{n(P+R)}{w+u}.
\]
The first inequality averages a chord (equality for a singleton), and the last identity includes \(v<n\), when \(w=R=0\). Write \(X=(P-R)/(P+R)\). Using \(\log x\ge2(x-1)/(x+1)\) for \(x\ge1\) and the harmonic mean inequality,
\[
 \log\frac MP
 =\sum_{j=0}^{n-1}\log\left(1+\frac v{u-j}\right)
 \ge \sum_{j=0}^{n-1}\frac{2v}{2(u-j)+v}
 \ge\frac{nv}{u+(v-n+1)/2}
 \ge\frac{nv}{u+w}\ge\frac vd X.
\]
Also \(\log(3P/(P+R))>1-R/P\ge X\), by \(\log3>1\) and \(\log(1+x)\le x\). Adding proves (4) strictly.

The elementary log bound follows by differentiation and is strict above 1. In particular \(\log3>1\). When \(b<u\), the interpolation term in the bound on \(p_0\) is positive and \(\log(1+x)<x\) makes the resulting inequality strict. Thus equality in (3) requires \(a+b=N\) and \(a\) minimizing \(D\), which also suffice.

## 3. Every sampling fraction at least 90%

Write \(m=N-n\ge1\), \(q=m/N\le1/10\), \(f=1-q\), \(L=\log(1/q)\), \(u=a/N\), \(v=b/N\). Let \(X,Y\) be the fractions **omitted** from the two groups and put
\[
 R=1-\mathbb E_F[(1-X)(1-Y)],\qquad
 s/t=\sqrt{1-R}/f .
\]
We only need \(R>1-f^2\).

### Rate estimates

We will use
\[
 D/N\le L+2.1/\sqrt m,\qquad
 \frac{D}{N K}\frac{\log4}{\log3}<1.8,
 \quad K=\frac{\log(f/q)}{1-2q}. \tag{5}
\]

For \(m\ge3\), choose \(i\) nearest to \(\sqrt m\), \(z=i/\sqrt m\). Then \(0.8\le z\le1.2\), \(i/m\le2/3\), and \(i(i-1)\le m\). The first two assertions follow directly for \(i=2\), and from \(i-1/2\le\sqrt m\le i+1/2\) for \(i\ge3\). Missing \(i\) given indices has probability \(\prod_{j=0}^{i-1}(m-j)/(N-j)\). Using \(-\log(1-j/m)\le j/(m-i+1)\) gives
\[
 (D/N-L)\sqrt m
 \le\frac{(\log3)/z+\sqrt m(i-1)/(2(m-i+1))+zqL}{1-i/N}
 \le\frac{1.1/z+0.731 z}{1-1/15}<2.1.
\]
Here \(qL\le0.1\log10<0.231\), and the maximum in the last expression is bounded at the endpoints by convexity.

For **all** \(m\ge1,\ q\le1/10\), the candidate \(i=1\) gives \(D/N\le(L+\log3)/(1-1/N)\). In particular, for \(m\le2\),
\[
 D/N-L\le\frac{1.1+qL}{1-q}<\frac{1.331}{0.9}<2.1/\sqrt2 .
\]

To prove the second bound for all omission counts, use the same singleton witness. Since \(-\log f\le q/f\le qL/2\),
\[
 \frac{D}{NK}\le(1+1.1/L)\frac{1-2q}{(1-q)(1-q/2)}
 \le (1+1.1/L)(1-q/2).
\]
The second inequality uses \((1-q)(1-q/2)^2\ge1-2q\). The right side is increasing in \(q\), since its derivative is
\(1.1(1-q/2)/(qL^2)-(1+1.1/L)/2>0\)
by \(qL^2\le4/e^2<1,\ L>2\). Multiplication by \(\log4/\log3\) gives an upper bound
\((1+1.1/2.30)(0.95)(1.27)=41021/23000<1.8\).
This proves (5).

### Bounding simultaneous omissions

For \(0\le x\le1\) the binary relative entropy satisfies
\[
 H(x,q)=x\log(x/q)+(1-x)\log((1-x)/f)\ge K(x-q)^2.
\]
Indeed the difference and its derivative vanish at \(q,1-q\), and its derivative vanishes also at \(1/2\). Its second derivative \(1/(x(1-x))-2K\) has at most two zeros and is positive at the ends. Rolle's theorem therefore forces the two outside stationary points to be minima, proving the inequality.

For any nonnegative weights on the omission indicators, the exponential moment of their sum is at most the corresponding independent Bernoulli moment with parameter \(q\). Expand the product into nonnegative multiples of probabilities that given indices were all omitted, each at most \(q^j\) for \(j\) such indices. For one centered indicator and parameter \(\lambda\ge0\), the log moment is
\[
 \log(f+qe^\lambda)-q\lambda
   =\max_{0\le x\le1}\{\lambda(x-q)-H(x,q)\}
   \le\lambda^2/(4K),
\]
by direct differentiation. Thus for \(Z=(X-q)_++(Y-q)_+\),
\[
 p\exp(\lambda\mathbb E_F Z)
 \le\mathbb E e^{\lambda Z}
 \le4\exp\big(\lambda^2(1/a+1/b)/(4K)\big).
\]
Use \(e^{x_+}\le1+e^x\) for each group to get the four terms. Optimizing gives \((\mathbb E_F Z)^2\le (1/a+1/b)\log(4/p)/K\). Pointwise, raising both omission fractions to at least \(q\) shows \(f^2-(1-X)(1-Y)\le fZ\). Rationalizing the difference of square roots and using (5) now yields
\[
 \frac{D(t-s)^2}{\log(3/p)}
 \le \frac{1.8(u+v)}{(f+\sqrt{1-R})^2}. \tag{6}
\]
For \(R\le0.8\) this is below one since \(u+v\le1\). Otherwise \(u\le q/R<0.125\), because \(R\le\mathbb E_F[X+Y]\le m/a\). Thus (6) suffices also when \(v\le0.32\), since \(1.8(0.125+0.32)<0.9^2\).

### Large omissions from a small group

It remains that \(R>0.8\), \(v>0.32\). Since \(Y\le q/v\), put \(y=\sqrt{1-\mathbb E_F X}\). We have
\[
 y\le\sqrt{0.2/(1-0.1/0.32)}<0.54,\qquad
 s/t\ge y\sqrt{1-q/v}/f\ge0.92 y.
\]
The last factor is bounded below at \(v=0.32,q=0.1\) by differentiation. The larger group cannot be missed, so \(p_0=\Pr(X=1)\le q^a\).

If \(p\ge5p_0\) then \(y^2\ge(4/5)/a\ge0.64/m\) because \(a<m/0.8\). The same independent moment estimate for the first group alone, optimized with the exact Bernoulli log moment, gives \(\log(1/p)\ge aH(1-y^2,q)\), as \(1-y^2>q\). Let \(h(x)=-x\log x-(1-x)\log(1-x)\). We have \(h(y^2)\le y(-2y\log y+y)\le 2y/\sqrt e<1.22y\), and hence
\[
 H(1-y^2,q)\ge L(1-y^2)-1.22y
 \ge (L+2.1/\sqrt m)(1-0.92y)^2.
\]
For the last inequality, after division by \(y\) use \(y\sqrt m\ge0.8\) and check
\[
 2.30(1.84-(1+0.92^2)y)-1.22-(2.1/0.8)(1-0.92y)^2>0
\]
at 0 and 0.54, which suffices by concavity. This proves (2) using (5) and \(Dt^2=av D/N\).

Finally, if \(p_0>0\), use (3) for \(p\le p_0\). On \([p_0,5p_0]\) we have the lower bound
\[
 s/t\ge0.92\sqrt{(1-p_0/p)/a}.
\]
This bound plus \(\sqrt{\log(3/p)/(Dt^2)}\) is concave in \(\log p\). At \(p_0\) it is at least one by (3). At \(5p_0\le1\), write \(w=0.92\sqrt{0.8/a}\). Since \(w\log(3/p_0)\ge w a L>\log5\), we have \(\log(3/(5p_0))\ge(1-w)^2 Dt^2\), proving the other endpoint. This completes (2) for all \(m\le N/10\).

## 4. Large samples away from the census

Suppose \(n\ge21\) and \(f=n/N\le0.9\). The [positive-product lemma](positive.md) proves (2) throughout this range. It uses (3) and the unconditional omission comparison from Section 3. Its proof combines an exponential moment estimate with the fact that a strictly positive product of two integer counts is at least their sum minus one. The [rational checker](positive.py) verifies 259 rectangles covering the compact region left by the analytic estimates.

## 5. All populations for \(2\le n\le20\), \(N\ge40\)

This part uses interval subdivision in two variables, independently of \(N\). First bound \(D\le D_*\) by binary witnesses. The checker lists \((D_*,j)\) for each \(n\), verifying witnesses directly for \(40\le N<200\). For \(N\ge200\) take \(i=\lceil jN/200\rceil\), so \(i/N\in[j/200,(j+1)/200]\subset[0,1/2]\). The chance of missing these \(i\) indices is at least
\[
 (1-i/(N-n+1))^n\ge ((200-n-j)/(201-n))^n.
\]
This proves the asserted rate caps by the scalar checks in the script.

Assume a violation of (2), so \(0\le s<t\le1/2\), and let \(q=\Pr_F(AB>0)\), \(m=n^2s^2\). By (3),
\[
 p>3e^{-D_*(t-s)^2},\quad
 q\ge1-p_0/p>1-e^{-D(2ts-s^2)}
 \ge 1-\exp\{1-(t/(t-s))^2\}. \tag{7}
\]
Here \(D(t-s)^2>\log(3/p)\ge\log 3>1\). Thus \(m\ge q>0\). Using \(e^x\ge 1+x\) in (7) gives \(n^2s^2>1-(1-s/t)^2\ge4s-4s^2\), hence \(n^2s>4-4s\).

The checker uses three more bounds. Write \(H=\lfloor n^2/4\rfloor\).
First,
\[
 n(n-1)t^2\le \mathbb E AB \le p m+(1-p)H. \tag{8}
\]
Indeed \(\mathbb E AB=n(n-1)ab/(N(N-1))\).
For the other two, put \(L=A+B\) and \(G(i,x)=\mathbb E(i-X)_+\) for \(X\) binomial with parameters \(n,x\). Then
\[
 m \ge hq-G(h+1,2t)/p \qquad(1\le h<n), \tag{9}
\]
\[
 m \ge j(\ell-j)
   -\{2(\ell-j)G(j,\alpha)+j G(\ell,2t)\}/p
          \qquad(2\le j,\ 2j\le\ell\le n), \tag{10}
\]
where \(\alpha=1/2-\sqrt{1/4-t^2}\).
For (9), \(AB\ge L-1\) whenever \(AB>0\), giving the pointwise lower bound \(h\mathbf1_{AB>0}-(h+1-L)_+\). For (10) use
\[
 AB\ge j(\ell-j)-j(\ell-L)_+
   -(\ell-j)((j-A)_++(j-B)_+).
\]
If both counts are at least \(j\), use \((A-j)(B-j)\ge0\). If, say, \(A<j\), the right side is at most \(A(\ell-j)-j(\ell-L)_+\le AB\), using \(B=L-A\).

To bound those losses, the group fractions are each at least \(\alpha\) because \(ab\le a(N-a),b(N-b)\), and their sum is at least \(2t\). For any count drawn without replacement, its expectation under a convex function is at most the corresponding binomial expectation. Here is a short proof. Draw a uniform \(n\)-subset and, independently, the multiplicity pattern of \(n\) independent uniform draws from \(N\) labels. Assign the positive multiplicities to distinct random members of the subset, uniformly. The resulting multiset has the independent-draw law by symmetry conditional on the pattern. Each subset member has conditional mean multiplicity one. Conditional Jensen proves the claim. The losses decrease in the binomial success probability by coupling. Conditional losses over \(F\) are at most unconditional losses divided by \(p\). These observations prove (9) and (10).

### Exact interval checks

The script covers the square \([0,1/2]^2\) by recursively quartering rectangles. In a rectangle \([t_0,r]\times[s_0,w]\) it uses \(m\le n^2w^2\), \(t\ge t_0\), and the lower bounds
\[
 p> 3(1-D_*(r-s_0)^2/256)^{256},\qquad
 q>1-(1+((r/(r-s_0))^2-1)/16)^{-16}.
\]
Both follow from (7) and \(1+x\le e^x\) after rejecting \(r\le s_0\). The base in the first bound is positive. Downward rounding of the probability bound and the lower bound for \(\alpha\) only weakens the tests. A rectangle is rejected if a necessary condition from (7)–(10), \(m\ge q\), or the elementary range bounds fails. In particular the strict inequalities in (7) allow rejection at equality in the tests using positive \(q\) or a positive loss divided by \(p\). In (10) the group loss is strictly positive because the binomial success probability is at most \(1/2\) and \(j>0\). No unresolved rectangle is accepted. This covers every real pair in the square.

## 6. Small populations and reproducibility

The remaining cases have \(3\le N<40,\ 2\le n\le\min(20,N-1)\). The [finite checker](check.py) generates the distribution in (1) for all disjoint group sizes and tests (2) at each positive end of ties. It also checks total multiplicity \(M\) and the first moment sum \(ab\binom{N-2}{n-2}\). The zero end is covered by (3). To see the exact comparison, write \(t^2=X/c,\ W_k/(kn^2)=Y/c\) with a common positive denominator. If \(X>Y\) and \(\ell\) is a lower bound for \(\log(3M/k)/D\), it suffices that
\[
 X+Y-c\ell\le0\quad\text{or}\quad (X+Y-c\ell)^2\le4XY .
\]
The rate uses an upper bound for \(D\), obtained by minimizing upper bounds at each candidate. First the script uses \(0.69\lfloor\log_2(3M/k)\rfloor\) for the log numerator, then a sharper lower bound when needed.

To enclose the logarithm of a rational number \(x\ge1\), write \(x=2^e(1+z)/(1-z)\) with \(0\le z\le1/3\). The sum \(2(z+z^3/3+z^5/5)\) bounds the residual logarithm from below. Add \(2z^7/[7(1-z^2)]\) for an upper bound. The same series through degree 15 at \(z=1/3\) certifies \(0.693147<\log2<0.693148\). No floating point comparison enters either certificate.

Run `python3 -IB check.py` and `python3 -IB positive.py`, in either order. They work with `-IBO` as well. The [recorded results](results.md) include the scalar checks, the two subdivisions and the finite enumeration. These checks together with the preceding arguments establish (2) in every range.

## 7. Equality

The upper bound in (1) now equals the binary lower bound. Fix a maximizing population and rank \(k\). Put \(T_k=\sqrt{\log(3M/k)/D}>0\). In the norm argument each supported coordinate satisfies \(t\le s+T_k\) by (2). Equality of the final bound forces equality throughout. The squared range is one, each supported coordinate has \(t=s+T_k\), and equality in the Euclidean triangle inequality makes \(s\) constant on the support of the weights. This includes the possibility \(s=0\) everywhere. In particular all supported \(t\)'s coincide.

Two positive gaps at \(i<j\) would give different squared factors \(i(N-i)/N^2\) and \(i(N-j)/N^2\). Thus there is just one positive gap, and its size is one. The population is binary. Equality of the root mean square with \(s_k\) forces the first \(k\) sample deviations to be equal, so the rank is in the minimum block of the corresponding product \(AB\).

### A positive minimum gives strict inequality

We give the estimate even for \(a+b<N\). Put \(q=N-n\). A positive minimum requires \(a>q\). Set \(d=a-q\), \(w=\sqrt{d/a}\). To minimize the product all \(q\) omissions must come from the two groups, since both remaining counts are positive. The product is strictly concave in the number omitted from the smaller group. The smaller endpoint product is \(db\), attained by omitting all \(q\) from that group, with both endpoints tied exactly for \(a=b\). Its multiplicity is \(L=(1+\mathbf 1_{a=b})\binom aq\).

Here \(q<N/2\) and \(q<n\), so the diagonal witness \(i=q\) gives \(D\le N^2\log(3M)/(qn)\). For the first block \(s=\sqrt{db}/n\), hence
\[
 \frac{N^2(t-s)_+^2}{qn}\le\frac{ab(1-w)^2}{qn}
 =\frac bn\frac{1-w}{1+w}\le\frac{1-w}{1+w}.
\]
Since \(M/\binom aq\ge(N/a)^q\ge2^q\), we have \(H=\log(3M/L)>q\log2\). By \(\binom ad\le(ea/d)^d\) and the tangent inequality \(\log x\le x/2+\log2-1\) at \(x=2\),
\[
 \log\binom aq\le d(1+2\log(1/w))\le\sqrt{ad}+(2\log2-1)d
 \le2\sqrt{ad}\log2.
\]
Thus
\[
 \log L\le (1+2\sqrt{ad})\log2
 < 2(d+\sqrt{ad})\log2
 =\frac{2w}{1-w}q\log2<\frac{2w}{1-w}H.
\]
It follows that \(D(t-s)_+^2< H\), proving strictness throughout the first block.

### The zero minimum

For a binary split of sizes \(i,N-i\), the minimum is zero exactly when \(P_i>0\). There are \(MP_i\) monochromatic samples. At any smaller rank the numerator stays fixed and the denominator increases. At the last zero rank the multiplier is \(\sqrt{2ni(N-i)/(N^2\log(3/P_i))}\), maximal precisely at the stated minimizers.

Finally equality in the tail assertion for some \(\delta\) entails \(k=M\delta\) samples satisfying the event. The rank bound must be attained there. Conversely, at a minimizing split \(\delta=P_i\) makes the threshold exactly \(\sigma\), and \(0<P_i<1\) because both monochromatic and mixed samples exist. This proves both directions.
