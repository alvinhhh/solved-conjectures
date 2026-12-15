# From one distance potential to a tight spherical design

[Result and verification](README.md) · [Source, Conjectures 4.2 and 4.3](https://arxiv.org/pdf/2612.17520v1#page=11)

**Theorem.** Let $d\ge2$ and $p\in\{4,6,7\}$. Suppose a finite list of points in $\mathbb R^d$ gives a constant sum of $2p$th powers of distances on a sphere of positive radius. Let $N>0$ count the points off its center with multiplicity. Then

$$
N\ge D(d,p),\qquad
(D(d,4),D(d,6),D(d,7))=
\left(\frac{d(d+3)}2,\frac{d(d+1)(d+5)}6,\frac{d(d+1)(d+2)}3\right).
$$

At equality the noncentral points lie on one concentric sphere and, after normalization, form a tight spherical $p$-design. In particular $D(8,7)=240$. With 240 points in all, none can be central and the design is the normalized $E_8$ root system up to an orthogonal transformation, by [Bannai and Sloane, Theorem 7](https://doi.org/10.4153/CJM-1981-038-7). Rescaling and translating proves Conjecture 4.2.

## The paired estimate

We use [Khandhawit's harmonic expansion and pair argument, equations (2)–(6) and Proposition 1.2](https://arxiv.org/pdf/2612.17520v1#page=2). The new step is a simultaneous estimate on the radial ratios. It gives a quantitative bound even when $N>D(d,p)$.

Translate and rescale the testing sphere to the unit sphere, then remove all central points, which contribute only constants. Write the remaining points as $r_i\xi_i$ with $r_i>0$ and $\|\xi_i\|=1$. Put $w_i=r_i^p$, $u_{ij}=\langle\xi_i,\xi_j\rangle$ and $\tau(r)=(r+r^{-1})/2$. For unit $x$, the summand is $(2r_i)^p(\tau(r_i)-\langle x,\xi_i\rangle)^p$. Let $H_\ell$ be the monic zonal spherical harmonic of degree $\ell$ as a polynomial in the inner product. Define $G_\ell$ by

$$
(t-u)^p=\sum_{\ell=0}^p(-1)^\ell\binom p\ell G_\ell(t)H_\ell(u).
$$

Write $g_{\ell i}=G_\ell(\tau(r_i))$. The formulas below show $g_{\ell i}>0$ for $1\le\ell\le p$, and $G_p=1$. Orthogonality of harmonic degrees gives $\sum_j w_jg_{\ell j}H_\ell(\langle x,\xi_j\rangle)=0$ for each $\ell>0$ in this range and every unit $x$.

Use the nonnegative $K=1+\sum_{\ell=1}^p b_\ell H_\ell$ with $K(1)=D=D(d,p)$ given below. Set

$$
R_{ij}=1+\sum_{\ell=1}^p\frac{w_jg_{\ell j}}{w_i g_{\ell i}} b_\ell H_\ell(u_{ij}).
$$

Taking $x=\xi_i$ gives $\sum_j R_{ij}=N$, and $R_{ii}=D$. For $r=r_i$, $s=r_j$, $u=u_{ij}$, put $A=\tau((r/s)^p)$, $\beta_\ell=\tau(g_{\ell i}/g_{\ell j})$. The paired contribution $W=w_i^2 R_{ij}+w_j^2 R_{ji}$ satisfies

$$
\frac{W}{2w_iw_j}-K(u)
=A-1+\sum_{\ell=1}^{p-1} b_\ell H_\ell(u)(\beta_\ell-1).
$$

For $r\ne s$ the right side divided by $A-1$ is the source's $M_p(r,s,u)$. We prove below it exceeds $1/8$. For equal radii the right side is zero. Since $2w_iw_j(A-1)=(w_i-w_j)^2$, summing the resulting bound over **ordered** pairs yields

$$
\sum_{i\ne j}\left(2w_iw_j K(u_{ij})+\frac18(w_i-w_j)^2\right)
\le 2(N-D)\sum_i w_i^2.
$$

In particular $N\ge D$. At equality the positive radii are equal and $K(u_{ij})=0$ for $i\ne j$. Thus directions cannot repeat, as $K(1)>0$. Removing the common weight in each harmonic degree and using the spherical addition formula gives zero sum on the directions for every harmonic of degree $1$ through $p$. By harmonic decomposition the average on the directions agrees with spherical average on every polynomial of degree at most $p$. Their count reaches the [spherical Fisher bound](https://doi.org/10.1007/BF03187604), so the design is tight. Conversely the distance sum is constant for such a design on a common radius, by the same expansion.

## The angular and radial factors

For $d=8,p=7$ we use exactly Khandhawit's $K(u)=\frac{640}3(1+u)u^2(u^2-1/4)^2$. We give the normalization for each dimension below.

Put $K^*=(1+u)^{p\bmod 2}E_p^2=\sum_{\ell=0}^p c_\ell H_\ell$ and $K=K^*/c_0$. The normalization and diagonal value are

| $p$ | $E_p(u)$ | $c_0$ | $K(1)=D(d,p)$ |
|---|---|---|---|
| 4 | $(d+2)u^2+2u-1$ | $2(d+3)/d$ | $d(d+3)/2$ |
| 6 | $(d+2)(d+4)u^3+3(d+2)u^2-3(d+2)u-3$ | $6(d+1)(d+5)/d$ | $d(d+1)(d+5)/6$ |
| 7 | $(d+4)u^3-3u$ | $6(d+1)/(d(d+2))$ | $d(d+1)(d+2)/3$ |

Write $a(k,j)=k!/(2^j j!(k-2j)!)$ and $L(i,j)=\prod_{t=i}^{i+j-1}(d+2t)$, with empty product one. The table follows by expanding with

$$
H_\ell(u)=\sum_{r=0}^{\lfloor\ell/2\rfloor}
 \frac{(-1)^r a(\ell,r)u^{\ell-2r}}{L(\ell-1-r,r)},\qquad
u^k=\sum_{j=0}^{\lfloor k/2\rfloor}
 \frac{a(k,j)H_{k-2j}(u)}{L(k-2j,j)}.
$$

Both formulas follow by coefficient comparison in the monic harmonic equation
$(1-u^2)H_\ell''-(d-1)uH_\ell'=-\ell(\ell+d-2)H_\ell$.
For the second formula apply the same operator to $u^k$ and use the expansion of $u^{k-2}$. These formulas include $d=2$.

For $1\le\ell\le p$ let $b_\ell=c_\ell/c_0$. Set $Q=L(0,p-1)$ and $B_\ell=Q c_\ell H_\ell$. In extracting the $H_\ell$ term of $u^k$ and expanding it back into powers of $u$, the two denominator index sets are disjoint subsets of $\{0,\ldots,p-2\}$. Thus each $B_\ell$ has integer polynomial coefficients in $z=d-2$. In particular $B_0=Qc_0>0$ and $B_\ell/B_0=b_\ell H_\ell$.

## Radial normalization

Let $\tau(t)=(t+t^{-1})/2$. Order the two values $\tau(r),\tau(s)$ as $T\ge S$, and put $x=T/S-1$, $y=S^2-1$. For $1\le\ell<p$, let $n=p-\ell$, $m=\lfloor n/2\rfloor$ and define

$$
C_\ell(x)=\sum_{j=0}^{m}a(n,j)L(\ell+j,m-j)
       (1+y)^{m-j}(1+x)^{n-2j}.
$$

The power expansion above and the expansion of $(T-u)^p$ give
$L(\ell,m)G_\ell(T)=S^{n-2m}C_\ell(x)$. Hence $G_\ell(T)/G_\ell(S)=C_\ell(x)/C_\ell(0)$.
Use the auxiliary polynomial $C_0=(1+x)^p$, set $\delta C=(C(x)-C(0))/x$ by polynomial division, and put $D_\ell=C_\ell(x)C_\ell(0)>0$ for $1\le\ell<p$. The polynomial checked is

$$
P=7B_0(\delta C_0)^2\prod_{k=1}^{p-1}D_k+
  8(1+x)^p\sum_{\ell=1}^{p-1}B_\ell(\delta C_\ell)^2
   \prod_{\substack{1\le k<p\\ k\ne\ell}}D_k.
$$

For $x>0$, write $A_*=\tau((T/S)^p)$ and $\beta_\ell=\tau(G_\ell(T)/G_\ell(S))$.
By $\tau(t)-1=(t-1)^2/(2t)$,

$$
\frac{x^2P}{16(1+x)^p B_0\prod_{k=1}^{p-1}D_k}
=\frac78(A_*-1)+\sum_{\ell=1}^{p-1}b_\ell H_\ell(u)(\beta_\ell-1).
$$

Since $\log\tau(e^t)=\log\cosh t$ has derivative of absolute value at most one, $A=\tau((r/s)^p)\ge A_*$. Positivity of $P$ therefore gives $M_p>1/8$ by the paired identity. If $x=0$ and $r\ne s$, all $\beta_\ell=1$ and $M_p=1$. This proves the estimate used above once the polynomial signs have been verified.

## Integer certificate and independent check

The file `verify.py` expands $P$ in monomials of $x,y,z$. On each interval $[a,b]$, it converts the angular coefficient of every monomial into degree $N=p-1$ Bernstein coefficients. For the power $u^k$, coefficient $j$ is

$$
\sum_{i=0}^{\min(j,k)}\binom{k}{i}a^{k-i}(b-a)^i
   \binom{j}{i}/\binom{N}{i}.
$$

The implementation multiplies by $N!8^N$. The endpoints are $-1,-1/2,0,1$ for degrees 4 and 6, and $-1,-1/2,-1/4,-1/8,0,1$ for degree 7. All entries are nonnegative. The row for $x^0y^0z^0$ is strictly positive on every interval, proving $P>0$ for all $x,y,z\ge0$.

| $p$ | Degrees in $(x,y,z)$ | Nonzero angular rows | Bernstein entries | Zero entries |
|---|---|---:|---:|---:|
| 4 | $(12,4,8)$ | 575 | 6,900 | 220 |
| 6 | $(25,12,20)$ | 7,020 | 126,360 | 3,536 |
| 7 | $(33,18,26)$ | 17,214 | 602,490 | 13,376 |

The file `crosscheck_fisher.py` independently constructs the monic harmonics by their differential equation and uses triangular elimination for both angular and radial expansions. For even $p=2m$, it obtains $E_p$ by scaling
$(H_{m+1}-H_m H_{m+1}(1)/H_m(1))/(u-1)$
to the displayed leading coefficient. For $p=7$ it uses $(d+4)H_3$ in dimension $d+2$. It first expands the cleared expression in $T,S$, dividing differences by $T-S$, and then substitutes $T=(1+x)S$, removes $S^{2(p-1+\lfloor p/2\rfloor)}$, and expands $S^2=1+y$.

For $e=\deg_d E_p$, each coefficient has degree in $d$ at most
$$
J=p-1+2e+2\sum_{n=1}^{p-1}\lfloor n/2\rfloor.
$$
The first two terms bound $B_\ell$, and each radial factor occurs twice, either directly or through its divided difference. The independent reconstruction matches every coefficient at $J+1$ distinct dimensions $d=2,\ldots,J+2$. The respective values of $J$ are 9, 21 and 26. Polynomial interpolation proves agreement identically.

The second check also substitutes $u=(a+bt)/(1+t)$ on every interval $[a,b]$ and expands $(1+t)^N f(u)$ directly for each angular row $f$. Its coefficients differ from the Bernstein entries only by positive binomial factors and denominator scaling. The counts of positive and zero entries agree.

[Commands and formal scope](README.md#verification)
