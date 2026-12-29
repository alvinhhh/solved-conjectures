# The minimum worst hitting time at fixed cycle rank

Let $G$ be a connected simple graph on $n$ vertices with $m=n-1+k$ edges. Write $H(x,y)$ for the mean first hitting time in simple random walk, with $H(y,y)=0$, and put $\varphi(G)=\max_{x,y}H(x,y)$.

**Theorem.** For every integer $k\ge1$ and
$$
 n\ge\max(8k-7,5k+6),
$$
the minimum of $\varphi$ is $2m+1=2n+2k-1$. Up to isomorphism the only minimizer is a star with $k$ pairwise disjoint edges added among its leaves.

This proves the common lower assertion of the two parts of [Zhu and Yang, Conjecture 5.5](https://www.tandfonline.com/doi/pdf/10.1080/09728600.2023.2182244#page=8) for each fixed positive cycle rank and all sufficiently large orders. The threshold need not be optimal.

For a fixed target $y$ let $h(x)=H(x,y)$ and $d(x)=\deg(x)$. By the first-step equations and cancellation over internal edges,
$$
 \sum_{w\sim x} (h(x)-h(w)) = d(x)\quad (x\ne y),\qquad
 \sum_{w\sim y} h(w) = 2m-d(y).
 \tag{1}
$$

## Excluding graphs without a leaf

Suppose $\varphi(G)\le M=2m+1$. If every degree is at least two, the set $B$ of vertices of degree at least three satisfies
$$
 \sum_{x\in B}(d(x)-2)=2k-2,\quad |B|\le2k-2,\quad
 \sum_{x\in B}d(x)\le6k-6.
$$
The union of their closed neighborhoods has size at most $8k-8<n$. Pick $y$ outside it. Both neighbors $a,b$ of $y$ have degree two. Write $u$ for the other neighbor of $a$, $v$ for that of $b$. They need not be distinct.

Set $f=M-h\ge0$. By (1),
$$
 h(a)+h(b)=2m-2,\qquad h(u)=2h(a)-2,\quad h(v)=2h(b)-2.
$$
Consequently
$$
 f(u)+f(v)=10,\quad f(a)=m-\tfrac12+\tfrac12 f(u),
 \quad f(b)=m-\tfrac12+\tfrac12 f(v).
$$
At each $z\ne y$ we have $\sum_{w\sim z} f(w)=d(z)(1+f(z))$. In the sum over the **set** $S=\{u,v\}$ retain the contribution of $a$ at $u$ and of $b$ at $v$. If $u=v$, these are still distinct terms. Since $|S|\le2$ and total degree excess is $2k-2$,
$$
 \begin{aligned}
 2k+2&\ge\sum_{z\in S} d(z)
 \ge \frac{f(a)}{1+f(u)}+\frac{f(b)}{1+f(v)}\\
 &=1+(m-1)\left(\frac1{1+f(u)}+\frac1{1+f(v)}\right)
 \ge 1+\frac{m-1}{3}.
 \end{aligned}
$$
The two positive denominators sum to $12$, so the sum of their reciprocals is at least $1/3$. This forces $m\le6k+4$, whereas $n\ge5k+6$ gives $m\ge6k+5$.

## A leaf forces the entire graph

Now take a leaf $y$ with neighbor $c$. By (1), $h(c)=2m-1$. Let $D$ be the set of endpoints of edges not incident to $c$. It is nonempty since $k\ge1$, and contains neither $c$ nor $y$. Every neighbor of a vertex of $D$ belongs to $D$ or equals $c$.

Choose $x\in D$ minimizing $h(x)-h(c)=s$. If $x$ missed $c$, the first-step equation would give $s\ge1+s$. Thus $x$ is adjacent to $c$ and $s\ge1+(d(x)-1)s/d(x)$, or $s\ge d(x)\ge2$. In particular every graph with a leaf and $k\ge1$ has $\varphi(G)\ge 2m+1$, without any size hypothesis. Under the assumed upper bound every $x\in D$ attains this same time to $y$, so the argument at each one forces adjacency to $c$ and degree two. All other vertices except $c$ are leaves adjacent to it. Hence the edges outside $c$ form a matching of size $k$.

## Attainment

There are enough vertices for $k$ disjoint edges and at least one remaining leaf. Times to the center are one from a leaf and two from either endpoint of a matching edge, by the two first-step equations. Every other vertex reaches a leaf target through $c$, so the largest time to such a target is $2+2m-1=2m+1$. For a matched target $z$ with partner $w$, (1) gives
$$
 H(c,z)+H(w,z)=2m-2,\qquad H(w,z)=1+\tfrac12 H(c,z).
$$
Thus $H(c,z)=(4m-6)/3$ and $H(w,z)=2m/3$. All other starts reach $c$ before $z$ and add at most two steps in expectation. This proves attainment and uniqueness.
