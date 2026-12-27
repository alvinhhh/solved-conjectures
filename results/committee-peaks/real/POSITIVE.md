# Positive real interpolation of committee coverage

Fix integers $1\le k\le m/2$. Put $B=\binom mk$, $A_i=\binom{m-i}k/B$ and
$$
p(r)=\sum_{i=0}^k(-1)^i\binom ki A_i^r.
$$
This is the exponential interpolation suggested by the discussion of real loads in [Burns, pp. 34–37](https://arxiv.org/pdf/1908.04810v1#page=34). Corollary 27 differentiates the one-bit objective. Conjecture 28 concerns the classic filter. No fractional sampling experiment is assumed.

**Theorem.** For every real $r\ge1$, $0<p(r)<1$ and $p'(r)>0$. In particular $-r\log p(r)/m$ has a finite attained maximum on that half-line.

## The polynomial basis

Write $d=m-2k$ and $D=z\,d/dz$. Use the shifted Jacobi polynomials $P_n^{(0,d)}(2z-1)$, writing their [Rodrigues formula](https://dlmf.nist.gov/18.5#ii) as
$$
R_n(z)=\frac{z^{-d}}{n!}\frac{d^n}{dz^n}[z^{d+n}(z-1)^n]
=\sum_{i=0}^n (-1)^i\binom ni\binom{d+2n-i}n z^{n-i}.
$$
They satisfy $R_n(1)=1$ and are orthogonal with weight $z^d$ on $[0,1]$ by integration by parts. Their squared norm is $1/(2n+d+1)$, by the same calculation against their leading term and the elementary beta integral. For $j<n$, integration by parts gives $\langle R_j,D R_n\rangle=1$ since the remaining integral pairs $R_n$ against a polynomial of degree $j$. Thus
$$
D R_n=nR_n+\sum_{j<n}(2j+d+1)R_j.
$$

On polynomials of degree at most $k$ define
$$
L=\sum_{c=1}^k \log(D+d+c)-\log(k!B)I
$$
by its diagonal action in the monomial basis. Then $Lz^{k-i}=\log(A_i)z^{k-i}$. Consequently
$$
p(1+s)=B^{-1}(e^{sL}R_k)(1),\qquad s\ge0.
$$

## The off-diagonal signs

For $j<n$, the $(j,n)$ entry of $L$ in the $R$ basis is
$$
(2j+d+1)\int_1^\infty w(t)
\frac{\prod_{h=j+2}^n(t-h)}{\prod_{h=j}^n(t+d+h)}\,dt,\qquad
w(t)=\min(k,\lfloor t\rfloor).
$$
Indeed, the scalar identity $\log a=\int_0^\infty((1+u)^{-1}-(a+u)^{-1})\,du$ reduces this to the inverse of $D+(d+t)I$. Inverting the triangular matrix above gives the negative of the displayed rational factor times $2j+d+1$. Each intermediate index $i$ contributes $1-(2i+d+1)/(t+d+i)$, as follows by summing over subsets of intermediate indices in the triangular inverse.

The [inversion argument](PAIRING.md) proves strict positivity of this integral, retaining the contribution of every intermediate factor in the reflected product. It applies for every $d\ge0$ and $k\ge n$.

## Conclusion

In the Jacobi basis $L$ is upper triangular with nonnegative off-diagonal entries and last diagonal entry zero. Adding a sufficiently large scalar multiple of the identity makes all entries nonnegative, so $e^{sL}$ has nonnegative entries and positive diagonal for $s\ge0$. The vector $LR_k$ has positive entries below degree $k$ and zero in degree $k$. Evaluation at one sums coefficients. This proves $p'(1+s)>0$ and $p(1)=1/B$. Since $p(r)\to1$ exponentially by the original finite sum, both the upper bound and attainment follow.

## A lower bound and the middle layer

**Theorem.** For $s\ge0$, write $q=1-k/m$, $x=1-q^s$, $C_j=\binom mj$, $C_{-1}=0$ and $W(x)=\sum_{j=0}^k(C_j-C_{j-1})x^j$. Then
$$
p(1+s)\ge W(x)/B\ge ((1+x)/2)^{\log_2 B}.
$$
In particular, **for $m=2k$ the unique real maximizer is $r=1$**, and its value is $m^{-1}\log B$.

To prove the first bound, expand $z^k$ in the $R_{k-j}$ basis. The coefficient of $R_{k-j}$ is
$$
w_j=(m-2j+1)\int_0^1 z^{d+k}R_{k-j}(z)\,dz
=\frac{(m-2j+1) k!(m-k)!}{j!(m-j+1)!}
=\frac{C_j-C_{j-1}}{B}.
$$
Here we used Rodrigues' formula and integration by parts. These weights are positive and sum to one. Write $B^{-1}e^{sL}R_k=\sum_{j=0}^k w_j F_j(s)R_{k-j}$. Since $Lz^k=0$, the evolution of $F$ has row sums zero. The off-diagonals are nonnegative by the first theorem, with transitions only to smaller indices. Thus $F_0=1$, and for $j>0$
$$
F_j(0)=0,\quad F_j'=\sum_{i<j}b_{ji}(F_i-F_j),\quad
\sum_{i<j}b_{ji}=-\log A_j\ge j\lambda,\qquad \lambda=-\log q,
$$
using $A_j=\prod_{h=0}^{j-1}(1-k/(m-h))$. Now $x'=\lambda(1-x)$. Inductively $F_i\ge x^i\ge x^{j-1}$ for $i<j$, so
$$
(F_j-x^j)' +(-\log A_j)(F_j-x^j)\ge(-\log A_j-j\lambda)(1-x)x^{j-1}\ge0.
$$
This proves the lower bound by summation.

For the second bound set $a=\log_2 B\ge k$ (compare $\binom{2k}k$ with $2^k$). The sign of the derivative of $W(x)/(1+x)^a$ is the sign of $(1+x)W'-aW$. Its coefficient at $x^j$, divided by $C_j-C_{j-1}$, is
$$
m-a-\frac{m+1}{m-2j+1}\quad (0\le j<k),\qquad k-a\quad(j=k).
$$
Hence coefficients change sign at most once, from positive to negative. The quotient takes value one at both endpoints $0,1$, so it is at least one throughout. This includes the constant case.

For $q=1/2$ the resulting estimate is
$$
-r\log p(r)\le a\,r[-\log(1-2^{-r})]\le a\log2=\log B.
$$
The last inequality is strict for $r>1$: $g(t)=-t\log(1-e^{-t})$ has derivative of the sign of $u\log u-(1-u)\log(1-u)$ at $u=e^{-t}$. The latter is strictly convex on $(0,1/2)$ with zero endpoint values, and antisymmetric under $u\mapsto1-u$.

## Strict peak comparisons

Denote the real maximum by $P_k(m)$, and put $L_0=\log 2$ and $D_0=1-L_0$.

**Theorem.** $P_2(m)>P_1(m)$ for every $m\ge4$. More generally, for each fixed positive integer $k$, $P_{k+1}(m)>P_k(m)$ for all sufficiently large $m$ (the threshold here may depend on $k$).

For the first assertion write $a_i=\log((m-i)/(m-i-1))$ for $i=0,1,2$. By the calculation with $g$, $mP_1=L_0^2/a_0$. In layer two take $r=L_0/(a_0+a_1)\ge1$. The first two terms in $p$ cancel and $p=\exp(-r(a_0+2a_1+a_2))$. The desired strict inequality at just this load is equivalent to $a_0a_2>a_1^2$. This follows by integrating the strict inequality $1/(m-1-t)<[(m-t)(m-2-t)]^{-1/2}$ over $0<t<1$ and using Cauchy–Schwarz.

For the general assertion we obtain, with $b=k-1$,
$$
P_k(m)=L_0^2\left[1-\frac{1}{2m}
+\frac{1}{m^2}\left(-\frac1{12}
+\left(\frac23-L_0\right)b
+\left(\frac1{4D_0}-\frac5{12}\right)b^2\right)\right]+O_k(m^{-3}).
$$
The quadratic coefficient is positive and exceeds $L_0-2/3$ (use $2/3<L_0<3/4$), proving the claim.

Here are details of the expansion. Put $u=1/m$, $\lambda=-\log(1-ku)$, $v=r\lambda$, $z=e^{-v}$ and $w=z/(1-z)$. For fixed $k$, all maximizers satisfy $v\to L_0$. Indeed, for $1\le r\le2$ the objective is at most $2\log B/m=o(1)$ by positivity and monotonicity. For $r\ge2$, the lower bound $p\ge(1-q^{r-1})^k\ge(1-e^{-v/2})^k$ from the first weighted sum bounds the objective by $v[-\log(1-e^{-v/2})]=2g(v/2)$, since $k/(m\lambda)\le1$. This tends to zero at both ends. On compact subintervals of $v>0$ the objective converges uniformly to $g(v)$, whose unique maximum is at $L_0$.

Write $(i)_a$ for the falling factorial. Expanding the logarithms of the individual factors $1-k/(m-h)$ gives
$$
r\log A_i=-v\left[i+\frac u2(i)_2+
u^2\left(\frac{(i)_3}{3}+\frac{k+2}{4}(i)_2\right)\right]+O_k(u^3).
$$
Use $\sum_i(-1)^i\binom ki z^i(i)_a=(1-z)^k(k)_a(-w)^a$ and $(i)_2^2=(i)_4+4(i)_3+2(i)_2$. Exponentiating and taking a logarithm gives
$$
\frac1k\log p=\log(1-z)-\frac{u v b w^2}{2}+u^2 T(v)+O_k(u^3),
$$
where
$$
T(v)=vb\left(\frac{k-2}{3}w^3-\frac{k+2}{4}w^2\right)
+\frac{v^2 b}{2}\left(\frac{6-4k}{4}w^4-(k-2)w^3+\frac{w^2}{2}\right).
$$
All remainders on fixed compact intervals hold through two $v$ derivatives by analyticity at $u=0$ after removing the singularity. Multiplying by $-vku/\lambda$, with $ku/\lambda=1-ku/2-k^2u^2/12+O_k(u^3)$, gives $g+uh+u^2j+O_k(u^3)$, where
$$
h(v)=-kg(v)/2+bv^2w^2/2,\qquad
j(L_0)/L_0^2=-1/12+(2/3-L_0)b+(L_0-5/12)b^2 .
$$
Now $g''(L_0)=-2D_0$, $h(L_0)=-L_0^2/2$ and $h'(L_0)=bL_0(1-2L_0)$. The maximizer is unique for large $m$ by strict local concavity, and equals $v=L_0+uh'(L_0)/(2D_0)+O_k(u^2)$. Its second-order value coefficient is $j(L_0)+h'(L_0)^2/(4D_0)$, as asserted.
