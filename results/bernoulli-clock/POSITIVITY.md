# The degree-preserving expansion

[Overview](README.md) · [Greatest multiplier and sharp rate](PROOF.md) · [Lean proof](../../lean/ClockAnswer.lean)

For $B_n(x)$ with $B_1(x)=x-1/2$, write
$B_n=\sum_{k=0}^nT_{n,k}P_{n,k}$ in the ordinary Bernstein basis
$P_{n,k}=\binom nkx^k(1-x)^{n-k}$. Differentiating gives

$$
T_{n+1,k+1}-T_{n+1,k}=T_{n,k},\qquad T_{n,0}=B_n(0).
$$

Conversely these equations construct the coefficients. The proposed expansion of $B_{n+1}$ has derivative $(n+1)B_n$ by induction from $B_0=1$, and its value at zero is correct. For $n\ge1$ the next row has equal endpoints since $B_{n+1}(1)=B_{n+1}(0)$. Summing the differences gives $\sum_{k=0}^nT_{n,k}=0$. These are also classical relations for [shifted sums of Bernoulli numbers](https://arxiv.org/pdf/2105.15049#page=3).

Let $z_{n,k}=2^nT_{n,k}/n!$. If row $n-1$ has absolute values at most $M$, then consecutive entries in row $n$ differ by at most $2M/n$. For fixed $k$ the zero sum gives

$$
(n+1)|z_{n,k}|\le\sum_{j=0}^n |z_{n,k}-z_{n,j}|
 \le\frac{2M}n\sum_{j=0}^n|k-j|\le(n+1)M.
$$

The last step pairs $j$ with $n-j$, using $|k-j|+|k-(n-j)|\le n$. The first three scaled rows are

$$
(-1,1),\qquad (1/3,-2/3,1/3),\qquad (0,2/9,-2/9,0).
$$

Hence $|z_{n,k}|\le2/9$ for every $n\ge3$. The ordinary coefficients of $1-2^n b_n$ are $1-z_{n,k}$, so their sharp range over $n\ge2$ is $[2/3,5/3]$, with both bounds attained at $n=2$. The weights in the density basis are these coefficients divided by $n+1$ and sum to one. At $n=1$ the weights are $(1,0)$. Evaluating any proposed representation at $0$ and $1/2$ forces both values, so strict positivity is impossible even on the half-open interval.
