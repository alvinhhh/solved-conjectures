# A strict reversal of the convex order

[Question and sources](README.md) · [Lean proof](../../lean/XuReversal.lean) · [Exact checks](verify.py)

Fix an integer $n\ge1$ and a real number $r>1$. Write $A_{n,r}\mu$ for the nearest law to $\mu$ among the laws $n^{-1}\sum_{i=1}^n\delta_{z_i}$, in the quantile distance $d_r$. Equal entries are allowed. We write $\mu\le_{\rm cx}\nu$ if every convex test function has expectation under $\mu$ at most its expectation under $\nu$. We work with finite $r$-th moments. All the examples below have bounded support.

**Theorem.** For every fixed $n$, the map $A_{n,r}$ preserves convex order exactly when $r=2$. For each $n\ge2$, a pair of symmetric measures with bounded densities exhibits strict reversal simultaneously for all $r\ne 2$ in this range. There is also a single pair with bounded densities for which the outputs are incomparable for every $n\ge1$ and every such $r\ne2$.

## Quantile blocks

Let $q_\mu$ be a quantile function and put $I_i=((i-1)/n,i/n)$. For $z_1\le\cdots\le z_n$, equation (2.2) of [Xu and Berger](https://www.math.ualberta.ca/~aberger/papers/constrained_jat.pdf) gives

$$
d_r\left(\mu,\frac1n\sum_i\delta_{z_i}\right)^r
=\sum_{i=1}^n\int_{I_i}|q_\mu(u)-z_i|^r\,du.
$$

Each summand is coercive and strictly convex in $z_i$, so it has a unique minimizer. The minimizer lies between the essential lower and upper bounds of its block, since moving toward the block from outside decreases the loss. The individual minimizers are therefore ordered, as in Theorem 5.5 of the paper. Call the minimizer the $r$-centre of its block.

For a sorted list of $3n$ equally weighted observations, each summand multiplied by $3n$ is simply a sum of three powers of distances. This is the finite model in the Lean proof. The score of any convex test function is its expectation multiplied by $3n$. Each output entry occurs three times in this comparison. Equal observations at cell boundaries cause no change to either calculation.

## A finite reversal for every size at least two

Let $n\ge2$. Choose $b=0$ for $1<r<2$ and $b=1$ for $r>2$. The top block of $\nu$ is $(0,b,1)$, the bottom block is $(-1,-b,0)$, and the remaining $n-2$ blocks consist of zeros. In $\mu$, replace each triple by three copies of its mean. Thus the only nonzero block means are $\pm m$ where $m=(b+1)/3$. Jensen's inequality gives $\mu\le_{\rm cx}\nu$, strictly for the square test.

Put $t=2^{1/(r-1)}$. In the top block the $r$-centre $c$ is

$$
c=\begin{cases}
1/(1+t), & 1<r<2,\\
t/(1+t), & r>2.
\end{cases}
$$

Indeed for $b=1$ the critical equation is $c^{r-1}=2(1-c)^{r-1}$. Reflection about $1/2$ handles $b=0$. Equivalently, the supporting lines to the three power losses at the displayed point have slopes summing to zero. The Lean argument uses this last fact via Bernoulli's inequality. Since $t>2$ in the first case and $t<2$ in the second, $0<c<m$.

Approximation leaves $\mu$ unchanged. In the output for $\nu$, the two entries $\pm m$ are replaced by $\pm c$, with the same middle zeros. For any convex $f$, $u\mapsto f(u)+f(-u)$ is even and convex, hence nondecreasing for $u\ge0$. Consequently

$$
A_{n,r}\nu\le_{\rm cx} A_{n,r}\mu,\qquad
A_{n,r}\mu\not\le_{\rm cx} A_{n,r}\nu.
$$

The test $f(u)=|u|$ gives the strict gap $2(m-c)/n$. Both output means are zero.

## One symmetric pair per size for all exponents

The next construction removes both the atoms and the dependence on $r$. Let $U$ be uniform on $[1,5/4]$, independent of a variable $D$ with probabilities $1/9,4/9,4/9$ at $-4,-1,2$. Take the top block of $\nu$ to have law $6+DU$ and that of $\mu$ to be uniform on $[11/2,13/2]$. Reflect the top block to form the bottom block in each law. Give each outer block mass $1/n$. Put the remaining mass, if any, uniformly on $[-1/2,1/2]$ in both laws. The top blocks are supported in $[1,17/2]$ so these are indeed quantile blocks. All densities are bounded.

Both top blocks have mean 6. For any convex $f$, the line through $(5,f(5))$ and $(7,f(7))$ lies above $f$ on $[5,7]$ and below it outside. The first comparison applies to the top block of $\mu$, the second to that of $\nu$. Taking expectations proves the input order, including after reflection.

The top centre of $\mu$ is 6 by symmetry. At $z=6$ the derivative of $\mathbb E|z-6-DU|^r$ is

$$
\frac{r\,\mathbb E U^{r-1}}9
 \left(4^{r-1}+4-4\cdot2^{r-1}\right)
=\frac{r\,\mathbb E U^{r-1}}9(2^{r-1}-2)^2.
$$

For every $r>1$ other than 2 it is positive. Strict convexity puts the centre of $\nu$ in $[1,6)$. As the inner blocks agree, the same two-entry comparison proves a strict reversal. It is impossible to reverse the order strictly at $n=1$, since a pair of comparable point masses must coincide.

## One pair for all sizes and exponents

Fix an irrational $p\in(0,1)$. On $(0,1)$ take

$$
q_\mu(u)=u+1-p,\qquad q_\nu(u)=u+\mathbf1_{\{u\ge p\}}.
$$

These are laws of density one on $[1-p,2-p]$ and $[0,p]\cup[1+p,2]$ respectively. Both have mean $3/2-p$. For $w\in[0,1]$ the integral of $q_\mu-q_\nu$ from 0 to $w$ is $\min((1-p)w,p(1-w))\ge0$. This gives the input convex order by the integrated quantile criterion recalled below.

All blocks of $\mu$ and all but one of $\nu$ are uniform on intervals, so their centres are their means. After translation and multiplication by $n$, the remaining block has quantile $u+L\mathbf1_{\{u\ge t\}}$ for $0<u<1$, with $L=n$ and $t=np-\lfloor np\rfloor\in(0,1)\setminus\{1/2\}$. Its mean is $A=1/2+(1-t)L$. We show that this mean is not its $r$-centre for any $r\ne2$ in the given range.

By reflection take $t<1/2$. Its density $g$ is one on $[0,t]\cup[t+L,1+L]$ and zero elsewhere. Write $B=1+L-A$, so $0<B<A$. Compare the masses at opposite distances from $A$ by setting $h(s)=g(A-s)-g(A+s)$ for $s>0$.

For $0<s<B$ both arguments are in $[0,1+L]$. The midpoint $t+L/2$ of the missing interval is strictly to the left of $A$. Thus whenever $A+s$ lies in that interval, $A-s$ does too. This proves $h(s)\le0$ below $B$. Above $B$, $h(s)\ge0$ and it equals one just below $A$. By the mean identity $\int s h(s)\,ds=0$, with the integral over $s>0$. The derivative of the loss at the mean, divided by $r$, is

$$
\int_0^\infty s^{r-1}h(s)\,ds
=\int_0^\infty s\left(s^{r-2}-B^{r-2}\right)h(s)\,ds .
$$

The last integrand is nonnegative for $r>2$ and nonpositive for $1<r<2$, with strict sign on an interval. The possible singular power at zero is harmless since the product is integrable. The derivative cannot vanish. A single block therefore changes the overall mean, so the outputs are incomparable by the two affine tests $x$ and $-x$.

## The positive case

For integrable laws set $K_\mu(u)=\int_u^1q_\mu(v)\,dv$. Convex order is equivalent to $K_\mu\le K_\nu$ and equality at zero. Indeed

$$
K_\mu(u)=\inf_{t\in\mathbb R}\big((1-u)t+\mathbb E_\mu(X-t)_+\big),\qquad
\mathbb E_\mu(X-t)_+=\sup_{u\in[0,1]}\big(K_\mu(u)-(1-u)t\big).
$$

Both identities follow by cutting the quantile at level $t$, with endpoint values by limits. Equal means and the inequalities on positive parts suffice for every convex test. Piecewise linear convex functions are affine functions plus nonnegative sums of these positive parts. Increasing maxima of finitely many supporting lines approximate any finite convex function, so subtracting one fixed supporting line and applying monotone convergence finishes the argument.

For $r=2$ each centre is its block mean. The integrated quantile of the output linearly interpolates $K_\mu$ at $0,1/n,\ldots,1$. This operation preserves both the pointwise inequalities and equality at zero. This is the known preservation theorem of [Baker](https://www.sciencedirect.com/science/article/pii/S0167715215003211).

The [Lean theorem](../../lean/XuReversal.lean) proves the finite reversal for every target size at least two. The simultaneous examples with densities and the positive case above are written arguments.
