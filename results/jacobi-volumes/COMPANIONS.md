# Three consequences of the volume calculation

[Question and answer](README.md) · [Signed-coordinate proof](PROOF.md)

These are written arguments. As before $a,b>-1$, $t\ge1$, $u=(t+1)/2$ and $v=(t-1)/2$.

## Convex polytopes for the full parameter range

For $n\ge1$ let $\Delta=\{x\ge0:\sum x_i\le1\}$, $\lambda_i=(n+b+1-i)/(a+i)$ for $1\le i\le n$, and $\Delta_\lambda=\operatorname{conv}(0,\lambda_1 e_1,\ldots,\lambda_n e_n)$. Then

$$
 P_n^{(a,b)}(t)=n!\binom{n+a}{n}\operatorname{vol}_n(u\Delta+v\Delta_\lambda).
$$

This gives convex polytopes even in the first Chebyshev case. It has a different advantage from the signed-coordinate construction, which recovers Nevskii's exact set at $a=b=0$.

This formula is a direct application of the classical mixed volumes of diagonal simplices. See [Shephard's computation as recorded by Huh, Lemma 36](https://arxiv.org/pdf/1008.4749#page=17) and the related [construction of Henk, Hernández Cifre and Saorín, Lemma 2.1](https://arxiv.org/pdf/1112.4741#page=5). Here is an elementary derivation for clarity.

For $x\ge0$, maximize the mass assigned to the second simplex. Choose $0\le y_i\le x_i$ with $\sum y_i/\lambda_i\le v$ to maximize $\sum y_i$. Membership in the Minkowski sum is equivalent to the remaining cost $\sum(x_i-y_i)$ being at most $u$. Since the $\lambda_i$ are decreasing and positive, filling in increasing index order is optimal. Indeed, if an earlier coordinate is unfilled while a later one is positive, moving an equal amount of budget from the later to the earlier one increases the sum. Repeating until an earlier coordinate fills or a later one empties gives the claimed allocation.

Partition according to the number $k$ of fully paid initial coordinates. For $k<n$, write

$$
 z_{k+1}=x_{k+1}-\lambda_{k+1}\left(v-\sum_{i\le k}x_i/\lambda_i\right),
 \qquad z_j=x_j\quad(j>k+1).
$$

The first $k$ coordinates range over $\sum_{i\le k}x_i/\lambda_i\le v$, $x_i\ge0$. The last $n-k$ range independently over $\sum_{j>k}z_j\le u$, $z_j\ge0$. For each fixed initial vector this is a translation of the last coordinates. Boundaries of the pieces have measure zero. The $k=n$ piece is the whole scaled second simplex. Hence

$$
\operatorname{vol}_n(u\Delta+v\Delta_\lambda)
 =\sum_{k=0}^n\frac{u^{n-k}v^k}{(n-k)!k!}\prod_{i=1}^k\lambda_i.
$$

The formula also holds for $v=0$ by direct evaluation. Since the product is $(n+b)(n+b-1)\cdots(n+b+1-k)/(1+a)_k$, multiplying by $(1+a)_n$ gives exactly the coefficients in [Section 4 of the proof](PROOF.md). The dimension-zero identity is $1=1$.

## A weighted integral on the unchanged region

Suppose $t>1$. Keep $E_{n,t}$ exactly as in the question and put $S_\pm=\sum_i x_i^\pm$. The signed-coordinate region has volume

$$
 \operatorname{vol}_n K_{n,t}^{a,b}
 =\int_{E_{n,t}}
 \left(1-\frac{S_+}{u}\right)^b
 \left(1-\frac{S_-}{v}\right)^a\,dx.
$$

Values on the boundary may be chosen arbitrarily. For $c>-1$, $m\ge1$ and $r>0$, the integral of $(1-\sum y_i/r)^c$ over $r\Delta$ in dimension $m$ equals

$$
 \frac{r^m}{(m-1)!}\int_0^1 s^{m-1}(1-s)^c\,ds
 =\frac{r^m}{(1+c)_m}.
$$

The first equality follows by differentiating the sublevel volumes $(rs)^m/m!$, the second by the beta integral. In dimension zero the integral is one. The two factors therefore reproduce the two sector volumes in each orthant, including when one factor is zero-dimensional. This proves the identity and integrability. The volume formula itself extends to $t=1$ without any singular weight.

## A direct recurrence for Nevskii's volumes

Nevskii also points out the value of deriving the volume recurrence directly, after [(4.8)](https://arxiv.org/pdf/2405.01254#page=13). Put $V_n=\operatorname{vol}_n E_{n,t}$. The sign decomposition alone gives

$$
 S_n=n!V_n=\sum_{k=0}^n\binom nk^2u^{n-k}v^k
 =\operatorname{CT}\big((u+z)(1+v/z)\big)^n,
$$

where $\operatorname{CT}$ takes the constant coefficient in $z$. Put $A=u+v+z+uv/z$ and $D=z\,d/dz$. Then $D^2A=A-(u+v)$ and $(DA)^2=A^2-2(u+v)A+(u-v)^2$. Every Laurent polynomial $B$ satisfies $\operatorname{CT}(DB)=0$, so for $n\ge1$

$$
0=\operatorname{CT}\,D(A^n DA)
=(n+1)S_{n+1}-(2n+1)(u+v)S_n+n(u-v)^2S_{n-1}.
$$

Now $u+v=t$ and $u-v=1$. Cancelling factorials yields

$$
 (n+1)^2 V_{n+1}=(2n+1)t V_n - V_{n-1},
 \qquad V_0=1,\quad V_1=t.
$$

This derivation starts from the two simplices in each orthant and uses no polynomial recurrence.
