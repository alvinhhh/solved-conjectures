# A single order with competitive ratio at most 10/3

Let $S$ consist of $n\ge1$ items. Item $x$ has nonnegative rewards $s_x(1)\ge\cdots\ge s_x(n)$. Set $s_x(t)=0$ for $t>n$. For a permutation $P$, the value through time $k$ is

$$
F_k(P)=\sum_{t=1}^k\sum_{i=1}^t s_{P(i)}(t).
$$

At step $i$, choose any remaining item maximizing

$$
\sum_{t=i}^{3i-1}s_x(t).
$$

Call the chosen score $M_i$. This rule knows the reward table but never uses the evaluation horizon $k$.

**Theorem.** For every order $P$ obtained by this rule, every permutation $Q$ and every $1\le k\le n$,
$$
F_k(Q)\le \frac{10}{3}F_k(P).
$$
This improves the upper endpoint of the open interval in [Born, Disser, Stahlberg and Thelen, §1.1](https://arxiv.org/pdf/2612.24552v1#page=2). The algorithm takes $O(n^2)$ additions, subtractions and comparisons using prefix sums for each row.

## 1. Rewards missed by the chosen order

Fix $k$ only for the analysis. Put $K=k+1$ and $G=F_k(P)$. Write $p(x)$ for the position of $x$ in $P$. The truncated row

$$
\ell_x(t)=s_x(t)\,\mathbf 1_{\{t<p(x)\}}
$$

is nonnegative and decreasing in the weak sense. Define $V_i=\max_x\sum_{t=i}^{K-1}\ell_x(t)$ for all $i\ge1$, taking empty sums to be zero. Thus $V_i$ is nonincreasing and vanishes for $i\ge K$.

At time $t$, the items already chosen by both orders contribute at most the reward of $P$ at that time. For the remaining contributions to $Q$, the item in its $i$th position contributes at most $V_i$ over all times. Hence

$$
F_k(Q)\le G+\sum_{i=1}^{K-1} V_i. \tag{1}
$$

For $1\le i<K$ put

$$
d_i=\min(2i,K-i),\qquad
U_i=\min_{1\le j\le i}\frac{M_j}{d_j},\qquad
c_i=\frac{d_i^2}{2i}.
$$

The running minimum makes $U_i$ nonincreasing, regardless of how the winning scores change. We claim

$$
V_i\le d_iU_i+V_{3i},\qquad
G\ge\sum_{i=1}^{K-1}c_i U_i. \tag{2}
$$

For any $j\le i$, both endpoints of $[j,\min(3j,K))$ are weakly earlier than those of $[i,\min(3i,K))$. Moving either endpoint of a nonempty window rightward cannot increase the average of a decreasing row. One can first extend the right endpoint and then advance the left one. At step $j$ each item $x$ either was available, so its truncated sum on the earlier window is at most $M_j$, or has zero truncated rewards there. Thus the average of $\ell_x$ on the later window is at most $M_j/d_j$ for every $j\le i$. Splitting the suffix at $\min(3i,K)$ and maximizing over $x$ proves the first inequality.

For the second, the first $d_i$ terms of the winning window have average at least $M_i/(2i)$. The item keeps earning thereafter. Its total contribution through $k$ is at least $d_i M_i/(2i)\ge c_i U_i$. Sum over $i$.

## 2. A comparison of prefix sums

For $1\le i<K$ define
$$
w_i=\begin{cases}
(1+\mathbf 1_{\{3\mid i\}})d_i & K\le8,\\
3d_i/2 & K\ge9.
\end{cases}
$$
For every $1\le h<K$ we will prove
$$
\sum_{i=1}^h w_i\le\frac73\sum_{i=1}^h c_i. \tag{3}
$$

For $K=2,\ldots,8$, direct substitution gives the following maxima of the left prefix sum divided by the unscaled capacity sum.

| $K$ | 2 | 3 | 4 | 5 | 6 | 7 | 8 |
| --- | --- | --- | --- | --- | --- | --- | --- |
| Maximum | $2$ | $4/3$ | $36/19$ | $240/121$ | $50/27$ | $280/137$ | $1960/943$ |

For $K\ge9$, write $a_i=c_i-9d_i/14$ and $m=\lfloor K/3\rfloor$. Then

$$
a_i=\begin{cases}
5i/7 & i\le m,\\
(K-i)(7K-16i)/(14i)& i>m.
\end{cases}
$$

These terms are first nonnegative and then nonpositive. It suffices to prove that their total sum is nonnegative. Write $H_n=\sum_{i=1}^n 1/i$. Expanding the second branch as $K^2/(2i)-23K/14+8i/7$ gives

$$
\sum_{i=1}^{K-1} a_i
=\frac5{14}m(m+1)+\frac{K^2}2(H_{K-1}-H_m)
-\frac{23}{14}K(K-1-m)+\frac47\big((K-1)K-m(m+1)\big).
$$

Here is a rational proof of the required sign. Put $K=3x+9+r$ with $r\in\{0,1,2\}$ and integer $x\ge0$, so $m=x+3$. It suffices to prove
$$
H_{K-1}-H_m\ge L_r(x),\qquad
L_r(x)=\frac{69x^2+B_r x+C_r}{7K^2}.
$$

| $r$ | $B_r$ | $C_r$ |
| --- | ---: | ---: |
| 0 | 372 | 501 |
| 1 | 439 | 696 |
| 2 | 506 | 927 |

Substituting in the sum gives the displayed coefficients except that the constant term for $r=0$ is $495$. We increase it to $501$ to make the induction step work. At $x=0$ the three comparisons are obtained by summing $1/4$ through $1/(8+r)$. For the induction step, the increase of the left side minus the increase of the right side is

$$
L_r(x)+\frac1K+\frac1{K+1}+\frac1{K+2}-\frac1{x+4}-L_r(x+1).
$$

After multiplication by $7K^2(K+3)^2(K+1)(K+2)(x+4)$, expansion gives the following coefficients in descending powers of $x$.

| $r$ | $x^4$ | $x^3$ | $x^2$ | $x$ | $1$ |
| --- | ---: | ---: | ---: | ---: | ---: |
| 0 | 216 | 3132 | 17172 | 42228 | 39312 |
| 1 | 270 | 3996 | 22026 | 53576 | 48512 |
| 2 | 270 | 4644 | 29802 | 84568 | 89536 |

All are positive. This proves the harmonic estimate by induction, and hence (3).

## 3. Collecting the suffixes

For $K\ge9$, monotonicity gives $3V_{3i}\le V_{3i-2}+V_{3i-1}+V_{3i}$. The triples are disjoint and $V$ vanishes past $k$. Summing (2) and moving one third of the total to the left gives $\sum V_i\le\frac32\sum d_i U_i$.

For $K\le8$, substitute the recurrence once more whenever $3i<K$. There is no further remainder since $9i\ge K$. Each multiple of three contributes its term $d_{3i}U_{3i}$ once more. In both cases we have $\sum V_i\le\sum w_i U_i$.

Finally put $U_K=0$. Multiply the prefix inequality (3) at $h$ by $U_h-U_{h+1}\ge0$ and sum over $h=1,\ldots,K-1$. Interchanging the finite sums gives

$$
\sum_{i=1}^{K-1}V_i\le\sum_{i=1}^{K-1} w_iU_i
\le\frac73\sum_{i=1}^{K-1}c_iU_i\le\frac73 G.
$$

Substituting in (1) proves the theorem, including zero payoffs and arbitrary ties.
