# The location of the forest record peak

Write $R(n,k)$ for the number of rooted forests on $[n]$ with exactly $k$ records. A vertex is a record if its label is the largest on its path from its component root, including the endpoints. In [Lillo, Rosas and Trandafir, §5.3](https://arxiv.org/html/2510.12536v1#S5.SS3), the peak for trees is determined and the asymptotic location for forests is left open.

[Stone, Theorem 1](https://github.com/blakestone-x/math/blob/f2bd9b0a8488cedf22a102f4bfce6dfc1bcea266/Combinatorics/Lillo-Rosas-Trandafir-Forest-Record-Peak-Uniform-Rayleigh-Local-Limit-20261225/audited.tex#L28-L44) gives the leading equivalent $j\sim\sqrt n$. Here we determine the logarithmic displacement and its constant term. The [refinement](REFINEMENT.md) goes one order further. The [finite proof](CONCAVITY.md) establishes strict log-concavity at every interior index, and [the crossing argument](CROSSING.md) shows how the peak moves from one row to the next.

The [tie bound](FEWTIES.md) uses an [analytic interpolation](CONTOUR.md). A separate [arithmetic test](TIES.md) rules out ties through order $10^8$, with [two independent enumerations](PARALLEL.md).

**Theorem.** Put $s=\sqrt n$ and $u=s+\log s+\gamma$, where $\gamma$ is Euler's constant. For every maximizing index $j$,
$$
 u-1-O((\log s)^2/s)\le j\le u+O((\log s)^2/s).
$$
In particular $j\sim\sqrt n$. More precisely $j=\lfloor u+O((\log s)^2/s)\rfloor$, with the possible perturbation inside the floor. At a distance greater than $C(\log s)^2/s$ from the integers, $u$ determines the unique maximizing index $\lfloor u\rfloor$ for all sufficiently large $n$ and an absolute $C$. A tie is not excluded in the exceptional windows. We use no assumption of log-concavity.

## 1. One coefficient and a positive series

Let $T=ze^T$ with constant term zero. By [Proposition 3.8(c)](https://arxiv.org/html/2510.12536v1#S3), the bivariate exponential generating function for the forests is $F(T,t)$ with
$$
 F(v,t)=e^v(1-tv)^{-1+1/t},\qquad
 \partial_v F=\frac{t(1-v)}{1-tv}F.
$$
Use
$$
 D(x)=\sum_{i\ge1}\frac{x^i}{i+1},\quad
 L(x)=\sum_{i\ge1}\frac{x^i}{i},\quad
 B(x)=\exp(L-D)=\sum_{i\ge0}b_i x^i,\quad C(x)=\frac{B(x)}{1-x}.
$$
Thus $B$ has nonnegative coefficients summing to $e$, $C=(1-x)^{-2}e^{-D}$ and $F(v,t)=(1-tv)^{-1}\exp(-vD(tv))$.

For $1\le k\le n$, set $A_k=\prod_{i=1}^{k-1}(1-i/n)$. With $D=D(x)$ put
$$
 W_k=e^D(1-D/n)^{n-k-1},\quad
 P_k=[x^{k-1}]C(x)(k-D)W_k.
$$
The inverse power at $k=n$ cancels against $k-D$. Then
$$
 \frac{R(n,k)}{n^{n-2}}= A_k P_k.                                      \tag{1}
$$
Indeed Lagrange inversion gives $(n-1)![v^{n-1}t^k]e^{nv}\partial_v F$ for $R(n,k)$. Put $x=tv$ after extracting the initial factor $t$. We need $[x^{k-1}v^{n-k}]\,(1-x)^{-2}(1-v)e^{(n-D)v}$. For $m=n-k$ the coefficient in $v$ in the last two factors is $(k-D)(n-D)^{m-1}/m!$, also valid for $m=0$. Factoring out $n^{m-1}$ proves (1).

## 2. Coefficient bounds

With $\ell_k=1+\log(k+1)$,
$$
 b_k=\frac{e}{k^2}+O(\ell_k/k^3),\quad
 g_k=[x^{k-1}]C=e-\frac ek+O(\ell_k/k^2),\quad
 d_k=[x^{k-1}]CD=e(H_k-1)+O(\ell_k/k),                               \tag{2}
$$
where $H_k=\sum_{i=1}^k1/i$. We also have $d_{k+1}-d_k=O(1/k)$.

Here are elementary details. Differentiating $B$ gives $k b_k=\sum_{j<k} b_j/(k-j+1)$. Summability first gives $b_k=O(1/k)$. Splitting at $k/2$, with the bound just obtained on the upper part and summability on the lower, gives $b_k=O(\ell_k/k^2)$. A second split gives $O(1/k^2)$ since $\ell_k^2/k^2=O(1/k)$. Now replacing $1/(k-j+1)$ by $1/k$ on the lower part costs $O(\ell_k/k^2)$ because $\sum_{j\le k} (1+j)b_j=O(\ell_k)$. The upper part costs $O(\ell_k/k^2)$ and extending the replacement sum to infinity costs $O(1/k^2)$. This proves the first estimate. Summing the tail proves the second. In $d_k=\sum_{i=1}^{k-1}g_{k-i}/(i+1)$ the replacement $g_{k-i}\mapsto e$ costs $O(\sum_{i=1}^{k-1}1/((k-i)(i+1)))=O(\ell_k/k)$. Finally $d_{k+1}-d_k=[x^k]BD=k b_k$.

## 3. A difference estimate with a controlled error

For series considered modulo $x^{K+1}$ use the norm
$$
 \|f\|_K=\sum_{j=0}^K|f_j|+\max_{0\le j\le K} j|f_j|.
$$
It is submultiplicative by convolution and $j=i+(j-i)$. Thus $\|D\|_K\le 1+\log(K+1)$ and $\|B\|_K=O(1)$ by (2). In particular
$$
 |[x^j]Cf|\le e\|f\|_K,\qquad
 j|[x^j]Bf|\le O(1)\|f\|_K\qquad(0\le j\le K).                         \tag{3}
$$

In the next estimates $k\le M s$ for any fixed $M$, $K=k$ and norms are truncated at $K$ for both $k$ and $k+1$. For large $n$ the series
$$
 \log W_k=\frac{k+1}{n}D-(n-k-1)\sum_{j\ge2}\frac{D^j}{j n^j}
$$
has norm $O_M(\ell_k/s)$ and its nonlinear part has norm $O(\ell_k^2/n)$. The exponential series gives, with $U_k=W_k-1-(k+1)D/n$,
$$
 \|U_k\|_K=O_M(\ell_k^2/n),\quad
 \|U_{k+1}-U_k\|_K=O_M(\ell_k^2/(ns)).
$$
For the second estimate use the exact identity $U_{k+1}-U_k=(D/n)(W_{k+1}-1)$. Hence for
$$
 c_k=\frac{k(k+1)}n-1,\qquad
 E_k=(k-D)W_k-k-c_kD=(k-D)U_k-\frac{k+1}{n}D^2
$$
we have $\|E_k\|_K=O_M(\ell_k^2/s)$ and $\|E_{k+1}-E_k\|_K=O_M(\ell_k^2/n)$.
Consequently
$$
 P_k=k g_k+c_k d_k+e_k,\qquad e_k=[x^{k-1}]C E_k=O_M(\ell_k^2/s),     \tag{4}
$$
and, for $a s\le k\le M s$ with $a>0$ fixed,
$$
 e_{k+1}-e_k=[x^k]\big(B E_k+C(E_{k+1}-E_k)\big)=O_{a,M}(\ell_k^2/n). \tag{5}
$$
Retaining the factor $k$ in (3) is what makes the estimate on first differences sharper than the estimate on values.

## 4. Global localization

For all $1\le k\le n$ the same logarithm estimate, now with $K=k$ and $|n-k-1|\le n$, gives
$$
 |P_k|\le C_0 k\exp((k+1)(1+\log(k+1))/n)
$$
for all sufficiently large $n$, since $(1+\log(n+1))^2/n$ stays bounded. Also $A_k\le \exp(-k(k-1)/(2n))$. Thus $A_k |P_k|/s$ tends uniformly to zero as $k/s\to\infty$ along $n\to\infty$, and likewise as $k/s\to0$. On every compact subinterval of $0<k/s<\infty$, (2) and (4) give
$$
 \frac{A_k P_k}{s}= e(k/s)\exp(-(k/s)^2/2)+o(1)
$$
uniformly, by summing $\log(1-i/n)=-i/n+O(i^2/n^2)$. The right side without the error has its strict maximum at $k/s=1$. Comparison with $\lfloor s\rfloor$ therefore gives $j/s\to1$ for **every** choice of maximizing indices.

## 5. The logarithmic and constant terms

Write $\Delta_k=(A_{k+1}P_{k+1}-A_kP_k)/A_k$. By (4)–(5), in $s/2\le k\le2s$,
$$
 \begin{aligned}
 \Delta_k={}&g_{k+1}+k b_k-\frac{k(k+1)}n g_{k+1}\\
 &+\frac{2(k+1)}n d_{k+1}+c_k k b_k-\frac{k}n c_{k+1}d_{k+1}
 +O(\ell_k^2/n).                                                     \tag{6}
 \end{aligned}
$$
Indeed $A_{k+1}/A_k=1-k/n$. The first line equals $e(1-k^2/n)+O(\ell_k/n)$ since the terms of order $1/k$ in $g_{k+1}+k b_k$ cancel. The second is $O(\ell_k/s)$. A maximizing index $j$ satisfies $\Delta_{j-1}\ge0\ge\Delta_j$. Together with §4 this first gives $j=s+O(\log s)$.

Now for $k=s+O(\log s)$ both $c_k$ and $c_{k+1}$ are $O(\ell_k/s)$. By (2), $d_{k+1}=e(\log s+\gamma-1)+O(\ell_k/s)$. Inserting these estimates into (6) yields
$$
 \frac{\Delta_k}e=\frac{2}{s}(s+\log s+\gamma-1-k)+O((\log s)^2/n).
$$
Using the two signs once more proves the theorem.
