# Maximum directed hitting time at fixed order and size

Let $G$ be a connected simple graph with $n$ vertices and $m=n-1+k$ edges. Write $H(x,y)$ for the expected number of steps of simple random walk from $x$ to the first visit to $y$, with $H(y,y)=0$.

For $0\le k\le\binom{n-1}2$, take the unique integers $t\ge 2$ and $1\le r\le t-1$ such that
$$
 k=\binom{t-1}2+r-1.
$$
Write $T=\binom t2$ and $\ell=n-t-1$, so $m=T+r+\ell$.

**Theorem.** If $\ell\ge0$, the maximum over $G,x,y$ is
$$
 \boxed{\ell^2+2\ell(T+r)+B,\qquad B=1+\frac{t^2-1}{r}.}
$$
Take a clique $K_t$ and one more vertex $v$ joined to exactly $r$ members of the clique. Attach an $\ell$-edge path from $v$ to $y$ (so $y=v$ if $\ell=0$). Choose $x$ in the clique outside the neighborhood of $v$. These graphs with these ordered endpoints are precisely the maximizers, up to isomorphism. If $\ell<0$, $G=K_n$ and the maximum is $n-1$ for $n\ge2$, attained for any distinct endpoints. For $n=1$ it is zero.

The complete case follows by the first-step equations. For all other graphs, existence and uniqueness of the parameters follow from successive triangular numbers. The argument below treats all admissible orders. For $r=1$ the path has length $\ell+1$ from the clique and the displayed value is $(\ell+1)^2+2T(\ell+1)+t-1$.

## First visits

Finiteness follows by bounding the chance of following a simple path to a nonempty target set in at most $n-1$ steps uniformly away from zero. In particular the strong Markov property applies at every first visit used below. For the times $h$ of hitting a set $A$, $h=0$ on $A$ and
$$
 \deg(z)h(z)=\deg(z)+\sum_{w\sim z}h(w)\quad(z\notin A).
$$
Summing over $U=V\setminus A$ cancels internal edges. If $a_z$ counts the neighbors of $z$ in $A$ and $e(U)$ counts internal edges, then
$$
 \sum_{z\in U}a_z(h(z)-1)=2e(U). \tag{1}
$$
Since $h(z)\ge1$ off $A$, each $z$ adjacent to $A$ has $h(z)\le1+2e(U)$. In particular for $A=\{y\}$ the sum of the times from the neighbors of $y$ is $2m-\deg(y)$.

## The dense base

Suppose $\ell=0$. Exactly $t-r$ edges are missing, so $d=\deg(y)\ge r$. Let $A_1$ be the maximum time from a neighbor of $y$, and put $q=t-d$. Every nonneighbor distinct from $y$ has at least $r$ neighbors in $N(y)$, since the $q$ missing edges at $y$ leave only $d-r$ other missing edges. Thus the time anywhere outside $N[y]$ is at most $A_1+(t-1)/r$. Indeed at a maximum there, if $c\ge r$ neighbors lie in $N(y)$, the first-step equation bounds the excess over $A_1$ by $\deg(z)/c\le(t-1)/r$.

At a neighbor attaining $A_1$, one step can reach $y$ and at most $q$ neighbors are outside $N[y]$. The same equation gives
$$
 A_1\le t+q(t-1)/r,\qquad H(x,y)\le t+(q+1)(t-1)/r\le B .
$$
Consequently equality forces $d=r$. All missing edges are then incident to $y$, the other vertices form a clique and both classes are nonempty. By symmetry and (1) the $r$ neighbors of $y$ have common time $1+2T/r$. The other clique vertices have time $(t-1)/r$ more, which is $B$. This also proves the stated equality description for the base.

## The neighborhood of an extremal target

For fixed order and size, choose an extremal triple $G,x,y$. The neighborhood $N(y)$ must be a clique. This is the edge replacement idea of [Brightwell and Winkler, Lemma 3](https://math.dartmouth.edu/~pw/papers/maxhit.pdf#page=7), which preserves the number of edges. Here are the details, including the case when removing $y$ disconnects the graph.

If $N(y)$ is not complete, choose nonadjacent $a,b$ in it with at least one reachable from $x$ in $G-y$. This is possible by choosing neighbors in different components if there are several. Order them so that $h(a)\ge h(b)$ for the original target times. Replace $ay$ by $ab$. Connectivity persists. In the new graph the old times satisfy
$$
 h(z)\le 1+\frac1{\deg'(z)}\sum_{w\sim' z} h(w)\quad(z\ne y),
$$
strictly at $a,b$. At $a$ the new numerator gains $h(b)>0$. At $b$ the right side after clearing the denominator gains $1+h(a)$ while the left gains $h(b)$. Thus the new times are at least the old ones by the minimum principle on their difference. A negative minimum would propagate to the zero boundary. Equality at $x$ would propagate in $G-y$ to an endpoint of the new edge, also impossible. Hence the replacement would strictly improve the maximum.

If $d=\deg(y)\ge2$, let $u$ minimize $h$ on $N(y)$. Every vertex outside $N[y]$ must hit $N(y)$ before $y$, so has time at least $h(u)$. Because $N(y)$ is a clique, the first-step equation at $u$ gives
$$
 (d+1)h(u)\ge \deg(u)+\sum_{w\in N(y)}h(w)\ge 2m .
$$
Subtracting the contributions of the other $d-1$ neighbors from the sum shows that every neighbor has time at most
$$
 2m-d-(d-1)\frac{2m}{d+1}\le (2m-1)-(2m/3+1). \tag{2}
$$

## The last two layers

Suppose $\ell\ge1$ and $d\ge2$. Use graph distance from $y$, and write $D$ for the largest distance. On a shortest path of length $D$, the induced graph is a path, and each of the $s_0=n-1-D$ vertices off it meets at most three consecutive path vertices. Hence
$$
 k\le \binom{s_0}2+2s_0=\binom{s_0+2}2-1 .
$$
As $k\ge\binom{t-1}2$ we have $s_0\ge t-2$ and $D\le\ell+2$.

Let $Q$ be the ball of radius $\ell$ about $y$. If $D>\ell$, write $|Q|=\ell+1+p$. We have $p\ge1$, since at least two vertices are in layer one. There are $s=t-p$ vertices outside $Q$, of which $a\ge1$ are at distance $\ell+1$ and $b=s-a$ at distance $\ell+2$.

Fix a shortest path through the first $\ell+1$ layers to one of the $a$ vertices. On $Q$ and that one vertex there are at most $\ell+1+3p+\binom p2$ edges by the same shortest path bound. Each other vertex in layer $\ell+1$ meets at most $p+1$ vertices of $Q$, and those in layer $\ell+2$ meet none. Thus
$$
 T+r+\ell\le\ell+1+3p+\binom p2+(p+1)(a-1)+\binom s2
 =\ell+T+t+p-(p+1)b.
$$
It follows that $b\le 1+(t-1-r)/(p+1)\le t/2$.

Consider the first hitting time of $Q$. Its maximum $A_2$ on layer $\ell+1$ bounds the value in the farthest layer up to an additive $b$. In fact at a maximum there, if $c\ge1$ edges lead to the preceding layer, its excess over $A_2$ is at most $\deg(z)/c\le1+(b-1)/c\le b$. At a vertex attaining $A_2$, let $e\ge1$ be the number of edges entering $Q$. It has at most $s-1$ neighbors outside $Q$, of which at most $b$ are in the farthest layer. Therefore
$$
 e A_2\le e+s-1+b^2,\qquad
 \max_x H(x,Q)\le s+b^2+b\le t-1+t^2/4+t/2. \tag{3}
$$
The estimate also holds if $b=0$ or if $D\le\ell$ (in the latter case the time is zero).

## Excluding a target of degree at least two

For $1\le j\le \ell$, a walk starting in layer $j$ takes at most $1+2(m-j)$ steps in expectation to reach layer $j-1$. Apply (1) to the ball of radius $j-1$ and note that at least $j$ edges of a shortest path are not internal to the exterior. At $j=1$ improve this by $2m/3+1$ using (2). Summing by first visits, adding unused positive layer bounds if necessary, gives for $x\ne y$
$$
 H(x,y)\le\ell^2+2\ell(T+r)+t-1+t^2/4+t/2-(2m/3+1).
$$
This is strictly below the displayed maximum. Indeed $m\ge T+2$ and $B\ge t+2$, whence
$$
 B+2m/3+1-(t-1+t^2/4+t/2)
 \ge (t^2-10t+64)/12>0 .
$$

## Removing a leaf

For a leaf target $y$ with neighbor $z$, (1) gives $H(z,y)=2m-1$. From any $x\ne y$ the time is $H_{G-y}(x,z)+2m-1$, since the walk cannot visit $y$ before $z$. Deleting the leaf keeps $k,t,r$ fixed and reduces $\ell$ by one. The proposed maximum increases by exactly $2m-1$ on reattaching it. Starting with the dense base, the construction therefore attains the bound at every order. The strict comparison above forces every maximizing target in the induction step to be a leaf. The equality description follows by induction.
