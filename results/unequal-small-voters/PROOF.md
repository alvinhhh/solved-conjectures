# Shapley–Shubik power with unequal small voters

Fix a positive integer $s$. Suppose every voter has an integer weight of at least $s$. Voters of weight at least $2s$ have aggregate Shapley–Shubik power at most twice their share of the total weight. The constant two is sharp for each fixed $s$.

Gafni, Lavi and Tennenholtz introduce this model in [footnote 1, pp. 103–104](https://jair.org/index.php/jair/article/download/13136/26720#page=5) of their [2021 JAIR paper](https://doi.org/10.1613/jair.1.13136). In [Section 7, pp. 116–117](https://jair.org/index.php/jair/article/download/13136/26720#page=18), they propose extending Theorem 3.1 and report finite tests in Table 1. This is an unnumbered proposal. Priority for the proof below is unconfirmed.

## Theorem

Take a finite nonempty set of labelled voters with positive integer weights $w_i$. Partition them into small voters of total weight $S$ and $r$ big voters of total weight $B$. Suppose there is a positive integer $d$ such that every small weight is at most $d$ and every big weight is at least $d$. In the proposed model one can take $d=2s-1$.

Fix any integer quota $1\le T\le S+B$. In a uniformly random order, the pivotal voter is the first whose addition makes the cumulative weight at least $T$. Write $\phi_i$ for the probability that voter $i$ is pivotal, and $\Phi$ for the sum of these probabilities over the big voters. Then

$$
\Phi\le \min\left\{1,\frac{B+r(d-1)}{S+rd}\right\}
\le \frac{2B}{S+B}.
$$

The total weight $S+B$ is positive. So is $D=S+rd$, the sum of the capped weights $v_i=\min(w_i,d)$, since each voter contributes a positive amount. The pivotal voter is always determined by the original weights. Neither the quota nor the weights need be multiples of $s$.

## A bound for one voter

Fix a big voter $i$ of weight $b$ and write $n$ for the number of other voters. We prove

$$
D\phi_i\le b-1+d.
$$

Use the insertion argument from [Theorem 3.2, p. 109](https://jair.org/index.php/jair/article/download/13136/26720#page=11). Order the other voters uniformly at random. In this order, write $x_j$ and $y_j=\min(x_j,d)$ for the original and capped weights at position $j$. Define $p_k=\sum_{j=1}^k x_j$ with $p_0=0$. The pivotal insertion slots for $i$ are

$$
K=\{k\in\{0,\ldots,n\}\mid T-b\le p_k<T\}.
$$

Choosing the slot uniformly and independently gives each full order the same probability. Hence $(n+1)\phi_i=\mathbb E|K|$.

**Counting the weights on both sides of a slot.** Set $y_0=y_{n+1}=0$. For each fixed $k$, let $F_k$ be the unordered set of the first $k$ labels. Conditional on $F_k$, the voter in position $k$ is uniform in $F_k$ when $k>0$. The voter in position $k+1$ is uniform among the remaining labels when $k<n$. Thus

$$
\mathbb E\left[k y_k+(n-k)y_{k+1}\mid F_k\right]
=\sum_{j\in F_k}v_j+\sum_{j\notin F_k,\ j\ne i}v_j=D-d.
$$

This holds at both endpoints, since an empty side contributes zero. Membership of $k$ in $K$ depends only on $F_k$. Multiplying by the membership indicator, taking expectations and summing over slots gives the identity

$$
(D-d)\mathbb E|K|=
\mathbb E\left[\sum_{k\in K}\bigl(k y_k+(n-k)y_{k+1}\bigr)\right].
$$

**Bounding the sum for a fixed order.** When $K$ is nonempty, increasing prefix weights make it an interval of consecutive integers $\ell,\ldots,u$. Every internal position $j$ contributes with coefficient $j+(n-j+1)=n+1$. Thus

$$
\sum_{k\in K}\bigl(k y_k+(n-k)y_{k+1}\bigr)
=(n+1)\sum_{j=\ell+1}^{u} y_j+\ell y_\ell+(n-u)y_{u+1}.
$$

The internal weights sum to at most $p_u-p_\ell$. Since $p_u<T$ and $p_\ell\ge T-b$, this integer difference is at most $b-1$. The two boundary terms together are at most $(n+1-|K|)d$. Therefore the sum is at most

$$
(n+1)(b-1)+(n+1-|K|)d.
$$

For $K=\varnothing$ the sum vanishes and this bound still holds. Taking expectations and moving $d\mathbb E|K|$ to the left gives

$$
D\mathbb E|K|\le(n+1)(b-1+d).
$$

Dividing by $n+1$ proves the individual bound. At $d=1$ this recovers the bound of Theorem 3.2.

## Aggregate power and sharpness

Summing over the $r$ big voters gives $D\Phi\le B+r(d-1)$. Exactly one voter is pivotal, so $\Phi\le1$. If $S<B$, this already gives the factor two. If $S\ge B$, use $B\ge rd$ and

$$
2B(S+rd)-(B+rd)(S+B)=(B-rd)(S-B)\ge0.
$$

Together with $B+r(d-1)\le B+rd$, this proves the theorem. It also covers the case of no big voters, when $\Phi=B=0$.

For sharpness take any fixed positive integer $s$ and any integer $k\ge2$. Give one voter weight $ks$, give each of $k-1$ others weight $s$, and set $T=ks$. The big voter alone meets the quota and all small voters together fall short. Therefore $\Phi=1$, giving

$$
\frac{\Phi}{B/(S+B)}=\frac{(2k-1)s}{ks}=2-\frac1k.
$$

This scales [Example 3.1, p. 105](https://jair.org/index.php/jair/article/download/13136/26720#page=7). The ratio is defined for $B>0$ and its supremum is two for each fixed $s$.

## Alternative integer proof using subsets

The Lean argument for the individual bound uses a potential on subsets. Let $U$ be the set of the $n$ other voters. For $E\subseteq U$ write $k=|E|$, $x=\sum_{j\in E}w_j$ and $A(E)=\mathbf 1_{\{T-b\le x<T\}}$. Set $C=b-1+d$ and define

$$
P(E)=
\begin{cases}
0 & x+b<T,\\
(n+1)(x+b-T)+kd & T-b\le x<T,\\
(n+1)C & x\ge T.
\end{cases}
$$

We have $P(\varnothing)\ge0$ and $P(U)+dA(U)\le(n+1)C$. In the middle case the latter bound uses $x+b-T\le b-1$.

For $j\in U\setminus E$, let $E'=E\cup\{j\}$. The key inequality is

$$
dA(E)+(n-k)v_j A(E)+(k+1)v_j A(E')
\le P(E')-P(E).
$$

There are four cases.

- If $x+b<T$, only the last term can contribute. When $A(E')=1$, the new potential is at least $(k+1)d$.
- If both sets are pivotal predecessor sets, the increase is $d+(n+1)w_j$, at least $d+(n+1)v_j$.
- If $A(E)=1$ and $x+w_j\ge T$, the increase is at least $(n+1-k)d$ because $x+b-T\le b-1$. This covers $d+(n-k)v_j$.
- If $x\ge T$, both sides vanish.

Multiply each edge inequality by $k!(n-k-1)!$ and sum over all pairs $(E,j)$ with $j\in U\setminus E$. Write $q(E)=k!(n-k)!$. Each internal subset has total incoming and outgoing weight $q(E)$, so the potential differences sum to $n!(P(U)-P(\varnothing))$.

For each subset $E$, the outgoing edges contribute $q(E)v_j A(E)$ for each $j\notin E$ in $U$, and the incoming edges give the same expression for each $j\in E$. Hence the terms involving $v_j$ total $(D-d)\sum_E q(E)A(E)$. The $dA(E)$ terms give $d\sum_{E\ne U}q(E)A(E)$. Restoring the missing top term on both sides yields

$$
D\sum_{E\subseteq U} q(E)A(E)
\le n!\bigl(P(U)+dA(U)-P(\varnothing)\bigr)
\le(n+1)!\,C.
$$

This also holds for $n=0$, when there are no edges and the two endpoints coincide. Exactly $q(E)$ orders place precisely $E$ before $i$, so division by $(n+1)!$ gives $D\phi_i\le C$.

## Real weights

The insertion proof also applies to positive real weights, a real separator $d>0$ and any real quota $0<T\le S+B$. The internal difference satisfies $p_u-p_\ell<b$. Using $b$ in place of $b-1$ gives $D\phi_i\le b+d$ and

$$
\Phi\le\min\left\{1,\frac{B+rd}{S+rd}\right\}\le\frac{2B}{S+B}.
$$

The [formal proof for real weights](../../lean/ScaleReal.lean) transfers the integer estimate by preserving all winning coalitions. At scale $L>0$ replace $w_i,d,T$ by their scaled ceilings $\lceil Lw_i\rceil,\lceil Ld\rceil,\lceil LT\rceil$. The separator permits equality, so the same two groups still satisfy its hypotheses. For a winning coalition, including one that reaches the quota exactly, its rounded sum is an integer at least $LT$. For each losing coalition $A$ write $w(A)=\sum_{i\in A}w_i$ and choose

$$
 L>\max_{A:\,w(A)<T}\frac{|A|}{T-w(A)}.
$$

The maximum exists since the electorate is finite and the empty set loses. The rounded weight of each losing coalition is at most $Lw(A)+|A|<LT$. Every permutation therefore has exactly the same pivot.

For a big voter of weight $b$, the new capped total is at least $LD$. The integer bound gives
$$
 LD\phi_i\le \lceil Lb\rceil-1+\lceil Ld\rceil<L(b+d)+1.
$$
Arbitrarily large $L$ are possible, so $D\phi_i\le b+d$. Summing proves the displayed bound, using $\Phi\le1$ for $S\le B$ and $(B-rd)(S-B)\ge0$ for $S\ge B$. The sharpness example works for every real $s>0$, with $d=2s$.
