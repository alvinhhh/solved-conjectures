# Exact finite-population standard deviation constant for two omissions

Let a uniform sample of size \(n=N-2\) be drawn without replacement from
\(x_1,\ldots,x_N\in[0,1]\), with \(N\ge3\). Write \(\sigma\) and \(s\)
for the standard deviations with divisors \(N\) and \(n\), respectively.
Let \(C(N,n)\) be the least \(c\) for which
\[
 \Pr\!\left\{\sigma-s\ge c\sqrt{\frac{\log(3/\delta)}{2n}}\right\}
 \le \delta \qquad (0<\delta<1)
\]
holds for every such population. All logarithms are natural.

## Theorem

Put \(M=\binom N2\), \(A=(N-1)/N\), \(K=2(N-2)/N\). Then
\[
 \boxed{\frac{N}{2(N-2)} C(N,N-2)^2 =
 \begin{cases}
 (2/3)/\log 3 & N=3,\\
 1/\log 9 & N=4,\\
 A/\log(3N/2) & 5\le N\le13,\\
 K/\log(3M) & N\ge14.
 \end{cases}}
\]
For every \(N\ge5\) the answer is the larger of the one-outlier
and two-outlier lower bounds. At \(N=4\) the two-outlier population
has two ways of leaving a constant sample. At \(N=3\) every sample is constant.
Up to permutation and reflection \(x\mapsto1-x\), the only populations attaining
the sharp ordered-deficit bound have one 1 for \(N=3\) or \(5\le N\le13\),
and two 1s for \(N=4\) or \(N\ge14\), with all other entries 0.

## Proof

### Reduction to ordered deficits

Set \(T=\sqrt N\,\sigma\). For a deleted pair \(e\), let \(R_e=\sqrt N\,s_e\)
and \(D_e=(T-R_e)_+\), where \(s_e\) is the standard deviation after deleting
\(e\). Order these values as \(D_1\ge\cdots\ge D_M\), counting multiplicities.
The quantity on the left of the boxed formula equals
\[
 \sup_{x\in[0,1]^N}\max_{1\le m\le M}
 \frac{D_m^2}{\log(3M/m)}. \tag{1}
\]
Indeed, for any positive candidate \(c\), let \(b=c\sqrt{N/(2n)}\).
If \(D_m\le b\sqrt{\log(3M/m)}\) for all \(m\), a violation at \(\delta\)
with \(m\) successful pairs gives \(m/M>\delta\) and hence
\(D_m\ge b\sqrt{\log(3/\delta)}> b\sqrt{\log(3M/m)}\), a contradiction.
Conversely, a strict failure of an ordered bound gives a violation for
\(\delta\) sufficiently close to \(m/M\) from below, including when \(m=M\).
This also handles ties and the non-strict inequality in the event.

For \(N\ge5\), one 1 among zeros gives \(D_{N-1}=\sqrt A\) by omitting
the 1. Two 1s among zeros give \(D_1=\sqrt K\) by omitting both.
These prove the two lower bounds. We now bound the other ranks.

### Loss of centered sum of squares

For an index set \(S\), let \(V(S)=\sum_{i\in S}(x_i-\bar x_S)^2\).
Write \(V_e=V([N]\setminus e)\) and \(L_e=T^2-V_e\), so that
\(R_e^2=NV_e/(N-2)\). With \(z_i=x_i-\bar x_{[N]}\), expanding about
the full mean gives
\[
 L_{\{i,j\}}=z_i^2+z_j^2+\frac{(z_i+z_j)^2}{N-2}
 \le \frac N{N-2}(z_i^2+z_j^2). \tag{2}
\]
Also, since \(\sum_{i<j}(z_i+z_j)^2=(N-2)T^2\), we have
\[
 \sum_e L_e=NT^2. \tag{3}
\]
For a uniform bound let \(u,v\) be the two deleted values minus the mean of
the retained values. Expanding about that mean gives
\[
 L_e=u^2+v^2-\frac{(u+v)^2}{N}
 =\frac{N-2}{2N}(u+v)^2+\frac12(u-v)^2\le K \quad(N\ge4). \tag{4}
\]
Indeed, the first expression is strictly convex in the two deleted values and
in the retained mean separately. Its maximum on the unit cube occurs only
at vertices, with possible values \(0,A,K\), and \(K>A\).
Equality requires both deleted values at one endpoint and every retained
value at the other. In particular, for a positive deficit \(d=T-R_e\),
\[
 d(2T-d)=T^2-R_e^2\le L_e\le K, \tag{5}
\]
so \(D_1^2\le K\). More generally if \(R_e\ge q T\), \(0\le q<1\), then
\[
 D_e^2\le K\frac{1-q}{1+q}. \tag{6}
\]
For a positive deficit this follows by multiplying (5) by
\((T-R_e)/(T+R_e)\). The zero case is immediate.

### Two pairs sharing an index

Suppose two distinct pairs share an index \(i\), with other indices \(j,k\).
First delete \(i\), obtaining centered sum of squares \(U^2\).
In general, removing a value \(x\) from \(r\) observations with mean \(b\)
and remaining mean \(b'\) reduces the centered sum of squares by
\[
 (x-b)^2+(r-1)(b'-b)^2=\frac r{r-1}(x-b)^2
 =\frac{r-1}r(x-b')^2.
\]
In particular \(T^2-U^2\le A\). Among \(j,k\), one has
squared deviation from this new mean at most \(U^2/2\). Deleting that
index next costs at most \((N-1)U^2/[2(N-2)]\), by the one-deletion
identity with population size \(N-1\) and deviation from its full mean.
Thus one of the two pairs satisfies
\[
 R_e^2\ge\frac{N(N-3)}{2(N-2)^2}U^2\ge\tfrac12(T^2-A)
 \qquad(N\ge4). \tag{7}
\]
Put \(a=\sqrt A\). If both deficits are at least \(a\), then \(T\ge a\)
and (5) gives \(a(2T-a)\le K<2A\), hence \(T<3a/2\).
For the pair in (7) we have
\[
 (T-a)^2\ge R_e^2\ge(T^2-a^2)/2,
\]
which implies \((T-a)(T-3a)\ge0\). Hence \(T=a\) and both retained
samples are constant. In fact (7) forces \(U=0\), and equality in the
one-deletion bound gives exactly the one-outlier population.
In particular the smaller of the two deficits is at most \(a\).

### Disjoint pairs and large ranks

Assume \(N\ge5\). For two disjoint pairs, (2) implies that one has
\(L_e\le NT^2/[2(N-2)]\). For this pair
\[
 R_e^2\ge \frac{N(N-4)}{2(N-2)^2}T^2
 =\left(\frac12-\frac{2}{(N-2)^2}\right)T^2\ge T^2/4.
\]
By (6) the smaller deficit has square at most \(K/3<A\).
Together with (7) this proves \(D_m^2\le A\) for every \(m\ge2\).
In (1) this suffices up through rank \(N-1\).

For \(m\ge N\), the graph formed by the top \(m\) pairs contains two
disjoint edges. Indeed, a family of pairwise intersecting edges is contained
in a star or a triangle. Given edges \(ij,ik\), any edge avoiding \(i\)
must be \(jk\), after which every edge lies in that triangle.
Consequently \(D_m^2\le K/3\) for \(m\ge N\).

Put \(m_0=2(N-2)\). For \(m\ge m_0\), (3) gives some top-\(m\) pair with
\(L_e\le NT^2/m\), hence \(R_e\ge q_m T\) where
\[
 q_m^2=\frac N{N-2}\left(1-\frac Nm\right).
\]
Here \(q_{m_0}\ge1/2\) by the disjoint-pair calculation, and \(q_m\)
increases to a value less than 1 at \(m=M\). The function
\[
 m\frac{1-q_m}{1+q_m}
 =\frac{N^2-2m}{(N-2)(1+q_m)^2}
\]
is decreasing. By (6) we therefore have \(mD_m^2\le m_0K/3\) on
this range. Since \(m\log(3M/m)\) increases up to \(M\)
(its derivative is at least \(\log 3-1>0\)), both ranges
\(N\le m\le m_0\) and \(m_0\le m\le M\) give
\[
 \frac{D_m^2}{\log(3M/m)}
 \le \frac{K/3}{\log(3M/m_0)}
 < \frac{A}{\log(3N/2)}. \tag{8}
\]
For the strict inequality, \(K<2A\) and
\(3M/m_0=(3N/2)(N-1)/[2(N-2)]\ge(3N/2)^{2/3}\).
For \(N\ge6\) this follows from \(3N/2\ge8\), and for \(N=5\)
it is \(5^3\ge(15/2)^2\).

Thus only ranks 1 and \(N-1\) can maximize (1) for \(N\ge5\), with the
equality cases already identified. The two-outlier bound is larger exactly
when
\[
 F(N)=(N-3)\log(3N/2)-(N-1)\log(N-1)>0.
\]
Since \(F''(x)=(2x-3)/(x^2(x-1))>0\), the signs
\(F(4)<0, F(13)<0, F(14)>0\) suffice by convexity.
They follow by comparing \((3N)^{N-3}\) with \(2^{N-3}(N-1)^{N-1}\)
at these three integers.

### Small populations

At \(N=4\), (4) gives \(D_1^2,D_2^2\le1\), and \((0,0,1,1)\)
attains \(D_2=1\). Any three pairs contain two sharing an index, so
\(D_3^2\le3/4\) by (7) and its consequence. Its ratio is at most
\((3/4)/\log6<1/\log9\) since \(9^3<6^4\).
Let \(h\) be the fourth smallest of the six absolute pair differences.
Indexing by the retained pair, \(R_e\) is its absolute difference, so
\(D_4=(T-h)_+\). The identity for the sum of squared pair differences gives
\[
 T^2=\tfrac14\sum_{i<j}(x_i-x_j)^2\le h^2+\tfrac12.
\]
Hence \(D_4^2<1/2\) if \(h>0\). If \(h=0\), at least four pairs
have equal entries, forcing all four values equal and \(D_4=0\).
Thus for every \(m\ge4\) the ratio is strictly below
\((1/2)/\log3=1/\log9\).

At \(N=3\), \(s=0\) always. The maximum of \(T^2\) occurs only at cube
vertices by strict convexity in each coordinate, and is \(2/3\) there
for a nonconstant vertex. Taking \(m=3\) in (1) gives the stated value.
