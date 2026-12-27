# Which pairs of fixed committee sizes reverse?

Write $P_k(m)=\max_{n\in\mathbb Z_{\ge1}}-(n/m)\log p_{m,k}(n)$ where $p$ is the probability that the union of $n$ independent uniform $k$-subsets of $[m]$ contains a further independent uniform $k$-subset. Logs are natural. This supplement concerns the first assertion of [Burns, Conjecture 28](https://arxiv.org/pdf/1908.04810v1#page=37) under the integer interpretation. All limits in $m$ keep the committee sizes fixed.

**Every adjacent pair reverses.** For every fixed $k\ge1$, each strict ordering between $P_k(m)$ and $P_{k+1}(m)$ occurs on a set of positive natural density among the even $m$. Let $\rho_k$ denote the density of $P_k>P_{k+1}$. Then
\[
 \rho_k=\frac12-2\alpha\,\frac{\log k}{k}+O(1/k)
 \quad (k\to\infty),\qquad
 \alpha=\frac{(\log 2)^2(5\log 2-2)}{12(1-\log 2)^2}.
\]
The limits are taken in the stated order. The same densities apply to all integers, to odd integers and within each fixed arithmetic progression of positive step.

**Criterion for any fixed pair.** Set $L=\log2$, $D=1-L$, $\beta=L^2/(2D)$, $b_j=L/2+(j-1)\beta$, $\gamma=L^2(1-2L)(2-L)/(2D^2)$ and $d_j(x)=\operatorname{dist}(x,j\mathbb Z)$. For $1\le k<l$ put
\[
 g=\gcd(k,l),\quad H=\operatorname{lcm}(k,l),\quad
 T=(l-k)(\alpha(l+k)+\gamma),\quad
 M=\frac{l^2}{4}-d_g\big((l-k)\beta+l/2\big)^2 .
\]
If $T>M$, then $P_k(m)<P_l(m)$ for every sufficiently large $m$. If $T<M$, both strict orderings have positive density. Equality of the two thresholds is impossible. In either case the density of $P_k>P_l$ is
\[
 \frac1H\big|\{0\le x<H:
 d_l(x-b_l)^2-d_k(x-b_k)^2>T\}\big|,
\]
where the bars denote interval length. This is a finite calculation using linear inequalities. Ties have density zero.

## Expansion of the discrete maximum

For a fixed $k$ put $u=1/m$, $t=nk/m$, $y=e^{-t}$. Inclusion–exclusion on the requested committee gives
\[
 p=\sum_{i=0}^k(-1)^i\binom ki
 \left[\prod_{r=0}^{k-1}\left(1-\frac{iu}{1-ru}\right)\right]^n.
\]
In a compact subinterval of $0<t<\infty$, the logarithm of the powered term is
\[
 -it-ut\,a_i-u^2t\,c_i+O_k(u^3),\qquad
 a_i=\frac{i(k-1)+i^2}{2},\quad
 c_i=\frac{i(k-1)(2k-1)+3i^2(k-1)+2i^3}{6}.
\]
Indeed, expand $\log(1-(r+i)u)-\log(1-ru)$ and multiply by $t/(ku)$. The singularity at zero is removable. All Taylor remainders here and below are uniform with two $t$ derivatives on each such compact interval. This smooth extension is used only near the integer maximizers.

For a polynomial $R$ write
\[
 [R]=\frac{\sum_i(-1)^i\binom ki y^i R(i)}{(1-y)^k},\qquad
 [(i)_{\underline j}]=(k)_{\underline j}(-y/(1-y))^j
\]
using falling factorials, by differentiating $(1-y)^k$. Thus
\[
 -\frac tk\log p=G(t)+u h_k(t)+u^2 j_k(t)+O_k(u^3),
\]
\[
 G(t)=-t\log(1-y),\quad h_k(t)=\frac{t^2}k[a],\quad
 j_k(t)=\frac{t^2}k[c]-\frac{t^3}{2k}([a^2]-[a]^2).
\]
Writing $z=y/(1-y)$ gives $h_k(t)=t^2(-kz+(k-1)z^2)/2$.
At $t=L$ we have $z=1,z'=-2$ and hence
\[
 h_k(L)=-L^2/2,\qquad h'_k(L)=-L-(k-2)L^2=-2Db_k.
\]
Here $[c]=(-k^3+6k^2-7k)/6$ and $[a^2]-[a]^2=(-k^3+8k^2-8k)/2$. Consequently
\[
 C_k:=j_k(L)+Db_k^2
 =\frac{L^2(-k^2+6k-7)}6+\frac{L^3(k^2-8k+8)}4+Db_k^2.
\]
Direct subtraction gives $(C_l-C_k)/D=T$.

To locate the maximum, first $1-p\le k e^{-t}$, giving vanishing efficiency as $t\to\infty$. For $n\ge k$, partition the draws into $k$ groups of size at least $\lfloor n/k\rfloor\ge n/(2k)$. Have group $j$ cover point $j$ of the query. Independence yields $p\ge(1-e^{-t/(2k)})^k$, giving vanishing efficiency as $t\to0$. If $n<k$, $p\ge1/\binom mk$ suffices. The limiting function $G$ has a unique maximum $G(L)=L^2$ with $G''(L)=-2D$. Indeed the sign of $G'$ is that of $y\log y-(1-y)\log(1-y)$, strictly convex with zero endpoints on $[0,1/2]$ and antisymmetric about $1/2$. The available grid $k\mathbb Z_{>0}/m$ approaches $L$, so every maximizing grid point tends to $L$.

Strict concavity now holds on a fixed neighborhood of $L$. By Taylor expansion or the implicit function theorem, the smooth maximizer there is $L-b_k/m+O_k(m^{-2})$ with value $L^2-L^2/(2m)+C_k/m^2+O_k(m^{-3})$. The best grid point is one of the two bracketing it. Taylor expansion at that smooth maximizer, with the same uniform error on both sides even for a tie, gives
\[
 P_k(m)=L^2-\frac{L^2}{2m}+\frac{C_k-D d_k(mL-b_k)^2}{m^2}+O_k(m^{-3}).
\]
The distance function is 1-Lipschitz, so the $O_k(m^{-2})$ uncertainty in the smooth maximizer affects only the displayed remainder.

## Threshold and density

Put $W(x)=d_l(x-b_l)^2-d_k(x-b_k)^2$. Then
\[
 \frac{m^2}D(P_k(m)-P_l(m))=W(mL)-T+O_{k,l}(1/m).
\]
On each interval of fixed nearest $l$-lattice point, $W$ is the maximum of affine functions, namely the difference of that squared distance and each candidate squared $k$-distance. A maximum over the interval is attained at an endpoint. These endpoints are $b_l+l/2+rl$ for $r\in\mathbb Z$. Minimizing their distance to $b_k+k\mathbb Z$ proves $\max W=M$. The minimum is nonpositive by taking $x=b_l$.

The elementary bounds $0.693147<L<0.693148$ give $0.623<\alpha<0.625$ and $-1.29<\gamma<-1.25$, in particular $T>0$. These bounds follow, for instance, from ten terms of $L=2\sum_{j\ge0}3^{-2j-1}/(2j+1)$ with the remaining terms bounded geometrically. For adjacent sizes $g=1$ and
\[
 M-T\ge\frac{k^2+2k}4-\alpha(2k+1)-\gamma
 >\frac{k^2-3k}4+\frac58>0 .
\]

By the Hermite–Lindemann theorem $L$ is transcendental since $e^L=2$. No segment of $W$ has slope zero, since equality of a pair of centers would force $(l-k)\beta$ rational. Also $T=M$ would give
\[
 T+\big((l-k)\beta+l/2-gz\big)^2-l^2/4=0
\]
for some integer $z$. This rational function in $L$ is nonzero. If its constant term vanishes, $Y=l/2-gz=\pm l/2$, and its quadratic coefficient is $(l-k)(Y+1-(l+k)/6)\ne0$. Transcendence rules out equality.

The sequence $mL$ is equidistributed modulo $H$ even along any fixed arithmetic progression, by [equidistribution of irrational rotations](https://people.math.osu.edu/costin.9/6212-2019/C.pdf#page=14). The level $W=T$ contains only finitely many points modulo $H$. Excluding arbitrarily short neighborhoods of these points makes the limiting sign uniform on the remaining compact set. This proves the density and eventual comparison statements.

## The limit for adjacent sizes

Let $X$ be uniform on $[0,k(k+1))$. Conditional on its fractional part, the integer part has independent uniform residues modulo $k$ and $k+1$ by the Chinese remainder theorem. Consequently $U=d_k(X-b_k)$ and $V=d_{k+1}(X-b_{k+1})$ are conditionally independent. Their conditional distribution functions are within $2/k$ and $2/(k+1)$ of the uniforms on $[0,k/2]$ and $[0,(k+1)/2]$, by counting grid points on an arc. The event $V>\sqrt{U^2+T}$ is monotone in each argument. Replacing each conditional law in turn changes its probability by $O(1/k)$, uniformly in the fractional part.

With $T=2\alpha k+O(1)$ it follows that
\[
 \rho_k=\frac4{k(k+1)}\int_0^{k/2}
  \left(\frac{k+1}2-\sqrt{u^2+T}\right)_+du+O(1/k).
\]
Dropping the positive part changes the integral by $O(1)$, because $\sqrt{(k+1)^2/4-T}=k/2+O(1)$ for large $k$ and the slope has magnitude at most one. For $a=k/2$,
\[
 \int_0^a(\sqrt{u^2+T}-u)\,du
 =\frac{a(\sqrt{a^2+T}-a)}2+
 \frac T2\log\frac{a+\sqrt{a^2+T}}{\sqrt T}
 =\frac T4\log k+O(k).
\]
Substitution gives $\rho_k=1/2-2\alpha(\log k)/k+O(1/k)$ as asserted.
