# The offline assignment constant on a circle

[Question](https://arxiv.org/pdf/2610.15776v1) · [Scope and references](README.md) · [Finite check](verify.py)

Put one unit-capacity facility at each integer modulo $n$, with $n\ge3$. Distance is shorter arc length on a circle of circumference $n$. Let $O_n$ be the expected minimum total cost of matching $n$ independent uniform requests to the facilities. Let $G_n$ be the expected cost of the nearest-available online rule. Then
$$
 O_n=\frac{\pi/2-1}{\sqrt{2\pi}}n^{3/2}+O(\sqrt{n\log n}),
 \qquad \frac{G_n}{O_n}\longrightarrow\frac{\pi}{2\pi-4}.
$$
These are the expectation and ratio of expectations in §11.1, question 2, of Rahat, Riad and Hasan.

## 1. Round to a lattice

Round each request to its nearest integer. The new requests are independent and uniform on the vertices. Write $R_n$ for the expected optimum after rounding. Every assignment changes cost by at most the sum of the rounding distances, so $|O_n-R_n|\le n/4$. This suffices for both limits. We will prove the exact identity
$$
 R_n=\sum_{k=1}^{n-1}\min(k,n-k)
 \binom nk(k/n)^k(1-k/n)^{n-k}. \tag{1}
$$
Section 4 improves the comparison of the two models.

Number the vertices $1,\ldots,n$ cyclically, let $A_i$ be their request counts, and set $S_0=0$, $S_i=\sum_{j=1}^i(A_j-1)$. Thus $S_n=S_0$. A signed net flow on the edge after $i$, positive clockwise, must have the form $S_i-c$ by conservation. Routing each assigned pair along a shortest arc therefore gives the lower bound
$$
 \min_{c\in\mathbb R}\sum_{i=0}^{n-1}|S_i-c|.
$$
Conversely choose an attained median, hence an integer $c$. Use the indicated signed flows, with one outgoing unit to a destination at each vertex and $A_i$ incoming units from local sources. Pair inputs with outputs at each vertex. Some cycle edge has zero flow, so the oriented positive flows are acyclic and all units decompose into paths. This realizes a bijection of cost at most the lower bound. This is the usual circular transport median formula.

Sort the $n$ heights as $Z_0\le\cdots\le Z_{n-1}$, retaining ties. The minimum equals
$$
 \sum_{k=1}^{n-1}\min(k,n-k)(Z_k-Z_{k-1}).
$$
Indeed each gap contributes once for each point on the side away from a median, with equal contributions from either choice at a half split.

## 2. The mean of one gap

For integrable exchangeable increments of finite support and $n$ heights (initial zero and $n-1$ partial sums), the mean gap at $1\le k<n$ is
$$
 \mathbb E[Z_k-Z_{k-1}]
 =\frac{\mathbb E S_k^+}{k}
  +\frac{\mathbb E S_{n-k}^-}{n-k}. \tag{2}
$$
Here $x^\pm=\max(\pm x,0)$. For independent identically distributed increments this is the difference of the two mean order statistics in [Pitman and Tang, (3.7)–(3.8)](https://www.columbia.edu/~wt2319/Extreme%20order.pdf#page=9), with walk length $n-1$. This use requires no independence between two segments of a conditioned walk.

For clarity, recover the exchangeable version using only the iid case. For a fixed list of $n-1$ real numbers sample $n-1$ labels with replacement, assigning probabilities $p_i$ to the individual labels even when values coincide. Both sides of (2) are expectations over the complete sample and therefore homogeneous polynomials of degree $n-1$ in the probabilities. Equality on the probability simplex gives equality throughout the positive orthant by scaling, hence equal coefficients. The coefficient of $\prod_i p_i$ sums over every permutation. Dividing by $(n-1)!$ proves (2) for a uniform permutation of the list. Mix over lists to obtain the claim.

Our increments are the first $n-1$ entries of an exchangeable zero-sum vector of length $n$. Thus $S_{n-k}$ has the law of $-S_k$, and $S_k$ has the law of $X-k$ for $X\sim\mathrm{Bin}(n,p)$ with $p=k/n$. Put $b_i=\Pr(X=i)$. The identity
$$
 (i-k)b_i=(1-p)\big(i b_i-(i+1)b_{i+1}\big)
$$
follows from the adjacent binomial probability ratio, taking $b_{n+1}=0$. Summing from $k$ through $n$ gives $\mathbb E S_k^+=k(1-p)b_k$. The two terms in (2) now sum to $b_k$. This proves (1).

## 3. The constant

Stirling's formula with remainder gives, uniformly for $1\le k\le n/2$,
$$
 k b_k =\frac{\sqrt n}{\sqrt{2\pi}}\sqrt{\frac{k}{n-k}}\,(1+O(1/k)).
$$
The error in this half sums to $O(\sqrt n)$ by comparison with $\sum k^{-1/2}$. Use symmetry on the other half. The function $\sqrt{x/(1-x)}$ is bounded and increasing on $[0,1/2]$, so the Riemann sum before multiplication by $\sqrt n$ differs from $n$ times its integral by $O(1)$, including any midpoint adjustment. Hence
$$
 R_n=\frac{2n^{3/2}}{\sqrt{2\pi}}
 \int_0^{1/2}\sqrt{\frac{x}{1-x}}\,dx+O(\sqrt n).
$$
Substitute $x=\sin^2 t$ to obtain $\pi/4-1/2$ for the integral. Section 1 transfers the leading term. The paper's Theorem 10 gives $G_n\sim \sqrt{\pi/2}\,n^{3/2}/4$, giving the stated ratio. No assertion about the best online rule is needed.

## 4. A smaller rounding error

First, $R_n\le O_n$. Randomly round each continuous point on a unit edge to the two endpoints with probabilities giving its original edge coordinate in expectation. Rounded points are still iid uniform vertices. For any fixed integer destination the distance function on that edge is the minimum of two affine functions and hence concave. Apply this rounding to an optimal continuous assignment and then reoptimize.

In the opposite direction use nearest rounding as in §1. Given the rounded positions, the original offsets are uniform on $[-1/2,1/2]$. Route the rounded optimum as in §1, giving priority to incoming edge flow for each local destination whenever possible. The routing depends only on rounded positions. For a request assigned away from its rounded vertex, extend the selected path along its first edge, adding or subtracting the offset according to direction. The first edge has length one, so this gives a route from the true position with unchanged expected length. A local assignment costs an extra $1/4$ in expectation.

Let $L$ be the largest multiplicity of any height among $S_0,\ldots,S_{n-1}$. A vertex with no incoming edge flow has preceding flow $\le0$ and following flow $\ge0$. At most $L$ such vertices have following flow zero. Each of the others begins a run of strictly positive flows. Since the flow can drop by at most one per step and at least one flow is zero, every run ends just before a distinct zero. Thus
$$
 0\le O_n-R_n\le\tfrac12\mathbb E L. \tag{3}
$$

To bound $L$, first take **independent** Poisson counts of mean one. Conditioning their sum to equal $n$ recovers the multinomial law, at a probability cost factor $O(\sqrt n)$ by Stirling. For a fixed integer level $b$ let $L_b$ count visits to $b$ at the first $n$ times starting at time zero. For any $1\le q\le n$,
$$
 \mathbb E_{\rm ind}\binom{L_b}{q}\le
 e^q\left(\sum_{d\ge0}\frac{C e^{-qd/n}}{\sqrt{1+d}}\right)^q
 \le (C'\sqrt{n/q})^q .
$$
Indeed expand over increasing observation times and use the first time and successive time differences as $q$ gaps. Over a gap $d$ the maximum point probability is at most $C/\sqrt{1+d}$, by the Poisson mode and Stirling. The gaps sum to less than $n$, which permits the exponential weight after paying $e^q$. Integral comparison gives the final bound.

In the conditioned model all heights are in $[-n,n]$. Since $(L-q)_+^q\le q!\sum_{b=-n}^n\binom{L_b}{q}$, taking expectations and $q$th roots yields
$$
 \mathbb E L\le q+C'\sqrt{nq}\,\big(O(n^{3/2})\big)^{1/q}.
$$
Taking $q=\lceil\log n\rceil$ proves the claimed remainder by (3).
