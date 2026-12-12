# A sharp quadratic upper bound for distinct rational powers

Let $w$ be a word of length $n$ over any alphabet. A *factor* is a contiguous subword. A nonempty word $v$ is a *rational power* if it is a prefix of the infinite repetition of a nonempty word $u$ and $|v|\ge 2|u|$. Equivalently, $v$ consists of at least two copies of $u$ followed by a possibly empty proper prefix of $u$. Write $\operatorname{RP}(w)$ for the number of **distinct factors** of $w$ that are rational powers. We count each word once, regardless of its occurrences or representations.

**Theorem.** With $\varphi=(1+\sqrt5)/2$, every finite word satisfies
$$
\boxed{\displaystyle
\operatorname{RP}(w)\ \le\ \frac{\varphi}{14}(n+1)^2+\frac n2.}
$$
For $n\ge1$ the final term can be replaced by $(n-|\operatorname{Alph}(w)|)/2$, where $\operatorname{Alph}(w)$ is the set of letters used by $w$.

The convention for rational powers is that of S. Li and Y. Song, [*On the number of rational power factors in a finite word*, §§2–3](https://arxiv.org/pdf/2605.14955v1#page=3). They obtain the upper coefficient $1/8$ and discuss the asymptotic problem in [§6](https://arxiv.org/pdf/2605.14955v1#page=15). We use their organization by primitive conjugacy classes and Rauzy graphs. For positive orders, our circuit bound is the estimate that Li and Song attribute to Brlek and Li in Lemma 4, restricted to the classes used here. Our class count uses the same principle as Li and Song’s Lemmas 5–6. We give proofs of all counting and graph estimates needed here.

The key restriction concerns an order at which two periodic classes exhaust the available cycles. Every different class visible later must have period at least the sum of the two periods. Below that sum plus the shorter period there is room for at most one new class. We use this restriction to separate intervals associated with successive pairs. A quadratic potential transfers an estimate from one such interval to the next, including gaps where there may be many active classes.

## 1. Periodic classes and their contributions

The empty word satisfies the theorem. Assume $n\ge1$, set $N=n+1$, and order the finite set of letters occurring in $w$ arbitrarily. Let $C(j)$ be the number of distinct length-$j$ factors, including $C(0)=1$ and $C(N)=0$. For $0\le j\le n$ put
$$
b(j)=C(j+1)-C(j),\qquad z_j=j+\tfrac12.
$$
Use the same midpoint $z_j$ for every integer $j\ge0$ in auxiliary sums. All intervals of orders are half-open, with **integer endpoints** $0\le a\le b$. We write $\sum_{[a,b)}g(z)$ for $\sum_{j=a}^{b-1}g(z_j)$, also allowing quantities depending on $j$ in the summand. In particular
$$
\sum_{[a,b)}z=(b^2-a^2)/2. \tag{1}
$$

A periodic class $P$ is a periodic two-sided sequence up to shift, with least positive period $p=p(P)$. This amounts to taking a primitive word of length $p$ up to cyclic rotation. Indeed the least period of a two-sided periodic sequence divides any period, by reducing modulo the least one. A repeated block therefore has length equal to the least period precisely when it is primitive, meaning that it is not a concatenation of two or more copies of a shorter word. Its phases are the starting positions modulo $p$. Two phases of the same sequence agreeing on $p$ successive letters are equal modulo $p$, since their difference would otherwise give a nonzero period less than $p$.

More generally, sequences of least periods $p,q$ that agree, after shifts, on $p+q$ consecutive letters belong to the same class. If $p<q$, the agreement makes the shift by $p$ preserve $q$ consecutive letters of the $q$-periodic sequence, hence all of it, a contradiction. The case $q<p$ is symmetric, and for $p=q$ even $p$ letters suffice.

Each rational power $v$ belongs to exactly one class $P$ in the following sense. It occurs as a block of $P$ and satisfies $|v|\ge2p(P)$. Existence follows by extending its repeating block periodically and taking the least period of that extension. For uniqueness, any two eligible periods have sum at most the length of the word, so the preceding comparison applies. We work with the finite collection $\mathcal P$ of classes obtained from rational power factors of $w$. Classes are distinguished even if their periods are equal.

Call $P$ *visible at order $j$* if every phase of $P$ gives a length-$(j+1)$ factor of $w$. Visibility passes to smaller orders by taking prefixes. It fails at $n$. It holds at $p$ because the first $2p$ letters of any rational power assigned to this class contain all $p$ windows of length $p+1$ starting at offsets $0,\ldots,p-1$. Write $e_P$ for the first order of failure. Thus
$$
p<e_P\le n,\qquad P\text{ is visible at }j\ \Longleftrightarrow\ j<e_P.
$$
Call $P$ *active* on $[p,e_P)$, and let $k(j)$ count the active classes. In particular $k(0)=0$. Visibility before the start of activity will be important.

Write $t_+=\max(0,t)$. Use the following cost for $z\ge p\ge0$ and its sum for integers $v\ge p\ge0$.
$$
f(z,p)=\min(p,z-p),\qquad
F(p,v)=\sum_{[p,v)} f(z,p)
       =\frac{(v-p)^2-(v-2p)_+^2}{2}. \tag{2}
$$
The formula follows from (1) by splitting at $2p$. For $v\ge2p$ it gives $F(p,v)=pv-3p^2/2$. Always $0\le f(z,p)\le z/2$ on its domain.

**Counting a class.** Put $m=e_P-p$ and choose a phase $h$ whose length-$(p+m+1)$ word is absent. Consider a factor of this class at length $2p+t$, $t\ge0$, starting at phase $i$. Let $a\in\{0,\ldots,p-1\}$ be the forward distance from $i$ to $h$ modulo $p$. The factor cannot include the absent word, so
$$
a+p+m+1>2p+t,\qquad
0\le p-1-a<\min(p,m-t).
$$
In particular $t<m$. At fixed length the value $p-1-a$ determines the phase and hence the word. The number of distinct factors in this class is therefore **at most**
$$
\sum_{t=0}^{m-1}\min(p,m-t)
 = \sum_{i=0}^{m-1}\min(p,i+1)
 = F(p,e_P)+\tfrac12\min(p,m). \tag{3}
$$
The last equality compares the terms at $i+1$ and $i+1/2$, which differ by $1/2$ precisely for $i<p$. The bound can be strict. In $01011010$ the alternating class has $p=m=2$. Both alternating words of length four occur and neither of length five occurs, so the count is two while (3) gives three.

## 2. Graph bounds and projection to smaller orders

At order $j$, the vertices are the distinct length-$j$ factors. Each distinct factor of length $j+1$ is a directed edge from its length-$j$ prefix to its length-$j$ suffix. At order zero the single vertex is the empty word and the edges are letter loops. We keep the edges as distinct objects even when they have the same endpoints. Sliding a window through $w$ gives a walk visiting every vertex, so the underlying undirected graph is connected.

A visible class $P$ gives a closed walk of length $p$ by reading its successive length-$(j+1)$ windows over one turn. We call this its trace. Reading the first letter of each edge cyclically recovers the periodic sequence. At an active order $j\ge p$ the source vertices are distinct during one turn, so the trace is a simple directed cycle. For $j<p$ the trace may repeat vertices and edges. If a class is visible at a higher order, taking the shorter prefixes of its windows produces exactly its trace here.

We use two elementary facts about finite directed graphs whose underlying undirected graph is connected. Write $V,E$ for their vertex and edge sets.

1. Deleting a single edge used by a closed walk preserves undirected connectivity. For a non-loop, the walk from its head up to the next occurrence of that edge in cyclic order returns to its tail without using the edge. This also covers a walk that traverses the edge many times.
2. If a nonempty vertex set $U$ contains both endpoints of every edge in a set $D_0\subseteq E$, then
   $$
   |D_0|-|U|\le |E|-|V|. \tag{4}
   $$
   Starting with $U$, repeatedly add a vertex outside the current set along an edge crossing the cut. This uses $|V|-|U|$ distinct edges outside $D_0$. In particular $|E|\ge |V|-1$ by starting with one vertex and no edges. When $D_0$ is a nonempty union of traces we may take $U$ to be its set of sources, since every target is also a source.

**Rank bound.** We claim that
$$
k(j)\le b(j)+1. \tag{5}
$$
In fact the estimate holds for any selected family of active cycles whose supports remain in a connected spanning subgraph, with $b(j)$ replaced by the current edge count minus the vertex count.

To see this, first note that the least length-$p$ rotation $u$ of a primitive period has no nonempty proper border, that is, no proper prefix that is also a suffix. Suppose there is a border of length $p-a$ with $0<a<p$. Compare $u$ with its rotation by $a$ letters to the left. The first $p-a$ letters agree. Since distinct rotations are distinct words and $u$ is least, its last $a$ letters must be strictly smaller than its first $a$ letters in lexicographic order. The rotation by $p-a$ would then be smaller than $u$, a contradiction.

Choose a class of largest period $p$ among those selected. Its edge starting with $u$ is absent from each other selected cycle. A shorter period $q$ on the same edge would give $u$ a border of length $p-q$, and another class of the same period would be identified by $u$. Delete this edge and remove the chosen class from the selection. Connectivity persists by fact 1 and the other cycles remain intact. Iterating leaves at least $|V|-1$ edges by fact 2. This proves the claim.

In particular the total number of active orders, counted with multiplicity, satisfies
$$
\sum_{P\in\mathcal P}(e_P-p(P))
=\sum_{j=1}^{n}k(j)
\le \sum_{j=1}^{n}(b(j)+1)=n-C(1).
$$
Combining with (3), define the total cost $\mathcal F$ and obtain
$$
\mathcal F=\sum_{P\in\mathcal P}F(p(P),e_P)
          =\sum_{j=0}^{n}\ \sum_{P\ \mathrm{active\ at}\ j} f(z_j,p(P)),
\qquad \operatorname{RP}(w)\le\mathcal F+\frac{n-C(1)}2. \tag{6}
$$

### What can still be visible?

We need the following restrictions on **all** visible classes at order $j$, including those that start activity later.

* If $b(j)<0$, there is no visible class. Indeed a trace has at least as many edges in its support as distinct sources, contrary to (4).
* If $b(j)=0$, at most one class is visible and its period is at most $C(j)$. To prove this, take any visible trace. Its support has exactly as many edges as sources by (4), so at each of its sources the outgoing edge in the support is unique. Any edge of another trace outside this support could be deleted, leaving a connected graph with fewer edges than vertices and still containing the first trace, which is impossible. All traces thus follow the same cycle. In detail, matching a source forces all subsequent edges and hence their first letters. A repeated source within one primitive turn would give a smaller shift preserving the entire periodic sequence. The sources are therefore distinct, proving the period bound, and any other trace gives the same class.

Now suppose $b(j)=1$ and two distinct classes $P,Q$ are active. Denote their periods by $x\ge y$ and set $s=x+y$. Then
$$
\begin{gathered}
\text{every other visible class has period at least }s,\\
\text{at most one other visible class has period below }s+y,\\
\text{if }j\ge s,\ \text{there is no other visible class.}
\end{gathered} \tag{7}
$$

Indeed every visible trace is supported on the union of the two cycles. An outside edge could be deleted while preserving connectivity and both cycles, contradicting the spanning-subgraph version of (5). On their union, (4) shows that the number of edges exceeds the number of sources by at most one. Thus there is at most one vertex with two exits and none with more. If there is no such vertex, every trace follows one of the two cycles by determinism.

Otherwise the unique branching vertex lies on both simple cycles, with one exit from each. Its length-$j$ word is shared by the two classes, so $j<s$ by the agreement criterion in §1. Every trace on the union reaches this vertex, since from any other point it follows one of the cycles until it arrives there. Starting there, either choice of edge forces a whole traversal of the corresponding simple cycle up to the next return. A primitive trace of length $r$ starting there returns to that vertex after $r$ steps. It splits into complete traversals of the two cycles. A different class must use both, for repetition of just one spells that class again. This requires $r\ge s$. If $r<s+y$, it uses each exactly once, and the two possible orders differ only by rotation. This proves (7), also when $x=y$.

## 3. Stopping order and the large-complexity case

Let $H$ be the first order $j\in\{0,\dots,n\}$ satisfying either of the following conditions.

* $b(j)\le0$.
* $b(j)=1$ and two distinct active classes have periods summing to at most $j$.

This order exists since $b(n)=-1$. Set
$$
D=C(H),\qquad A=N-D.
$$
The integer $b(j)$ is at least one for $j<H$. From $C(0)=1$ and the number of length-$H$ windows we obtain
$$
H+1\le D\le N-H,\qquad H\le \min(A,D),\qquad
\sum_{j=0}^{H-1}(b(j)-1)=D-1-H. \tag{8}
$$

For $0\le j\le N$ let $T(j)=\sum_{i=j}^{n}k(i)$, with $T(N)=0$. This counts all remaining active orders, including intervals yet to start. Summing (5) gives
$$
T(j)\le N-j-C(j).
$$
Up to and including the first order with $b(j)<0$, the complexity is nondecreasing, so $C(j)\ge D$ from $H$ through that order. At that first negative order no class is visible, so no active orders remain then or later. Consequently
$$
T(j)\le (A-j)_+\quad (H\le j\le N). \tag{9}
$$

Write $\gamma=\varphi/14$, $\lambda=2-\varphi$ and $\kappa=1+\varphi=\varphi^2$. Then $\lambda\kappa=1$ and $3-\lambda=\kappa$. Formula (2) implies
$$
2F(p,v)\le\lambda(v^2-p^2)\qquad (v\ge p). \tag{10}
$$
For $v\le2p$ use $v-p\le(v+p)/3$ and $\lambda>1/3$. For $v\ge2p$ the difference between the right and left sides is $\lambda(v-\kappa p)^2$.

Suppose first that $D\ge N/3$. From (1) and (10) we have $\mathcal F\le\lambda\sum_{j=0}^{n} z_j k(j)$. To estimate this last sum, use
$$
\frac{T(j)+T(j+1)}2
=z_j k(j)+(j+1)T(j+1)-jT(j).
$$
The boundary terms telescope to zero over the entire range. On the prefix, the sum of the left sides is
$$
\begin{aligned}
H T(H)+\sum_{j=0}^{H-1} z_j k(j)
&\le H(A-H)+H^2+H(D-H)\\
&=H(N-H).
\end{aligned}
$$
Here (5) gives $k(j)\le2+(b(j)-1)$, and we used (8), (9) and $z_j\le H$ for $j<H$. Over the remaining orders (9) bounds the sum of the left sides by $(A-H)^2/2$ since $A$ is an integer. Using $H\le A\le 2N/3$ gives
$$
\begin{aligned}
\mathcal F
 &\le \lambda\bigl(H(N-H)+(A-H)^2/2\bigr)\\
 &\le \lambda\bigl(H(N-H)+(2N/3-H)^2/2\bigr)\\
 &= \lambda\bigl(5N^2/18-(H-N/3)^2/2\bigr)
 \le \gamma N^2 .
\end{aligned} \tag{11}
$$
For the last step $5\lambda/18<.107<\gamma$. All terminating decimals in the proof are exact rationals.

It remains to consider $D\le N/3$, when $A\ge2D$. The next three sections prove the prefix bound
$$
\sum_{j=0}^{H-1}\ \sum_{P\ \mathrm{active\ at}\ j} f(z_j,p(P))\le cD^2,
\qquad c=6-\tfrac72\varphi . \tag{12}
$$
The proof of (12) itself works for every $D$.

## 4. Pairs, intervals and the quadratic potential

Allocate $2c z_j b(j)$ at each order $j<H$. The balance at an endpoint is the total allocation so far minus the costs charged so far. We will show that the allocation pays all prefix costs. Indeed the whole allocation is at most
$$
\sum_{j=0}^{H-1} 2c z_j b(j)
\le cH^2+2cH(D-H)
= cD^2-c(D-H)^2 \tag{13}
$$
by (1) and (8).

Call $j<H$ a *pair order* when $b(j)=1$ and $k(j)=2$. For each distinct unordered pair of classes occurring at a pair order, choose its first such order $j_*$. With periods $x\ge y$ and $s=x+y$, we have $x\le j_*<s$ by activity and the definition of $H$. Assign the pair the interval
$$
[x,\min(s,H)),
$$
called its *stage*. It is full if $s\le H$. These stages have the following properties.

1. In order of increasing $j_*$, the stages are disjoint and ordered. Indeed a later different pair has a class outside the earlier pair. That class is visible at the earlier $j_*$ by projection, so its period is at least the earlier $s$ by (7). The later stage thus begins at or after $s$.
2. From $x$ through $j_*$ both defining classes are active because their active sets are intervals. There are at most $b(j)-1$ extra classes by (5). After $j_*$ and before the end of the stage any active class outside the two would be visible at $j_*$ and have period at least $s$, impossible at $j<s$. Consequently throughout the stage the total cost at $z=z_j$ is at most
   $$
   f(z,x)+f(z,y)+(b(j)-1)z/2. \tag{14}
   $$
   This is safe even if one or both classes disappear. The last term fits inside $2cz(b(j)-1)$ since $2c>1/2$.
3. The intervening intervals, including an initial or final interval if needed, will be called *gaps*. In any gap $b(j)=1$ implies $k(j)\le1$, since each pair order lies in its pair's stage. When the preceding stage is full, call its two classes old in the next gap. Any other active class in that gap has period at least $s$ by (7), so it starts activity inside the gap. In the initial gap use $s=0$ and no old classes.

For the potential put
$$
d=26-16\varphi,\qquad d\kappa=10-6\varphi=2c-2+\varphi,\qquad d\varphi=10\varphi-16 .
$$
The elementary bounds used below are
$$
1.61803<\varphi<1.61804,\qquad
.3368<c<.337,\qquad .111<d<.112,\qquad
d\kappa>.29,\qquad d\varphi<.181 . \tag{15}
$$
Indeed $t^2-t-1$ has numerators $-89191$ and $134416$ at the indicated endpoints over the denominator $10^{10}$, and the remaining estimates follow by substitution.

The potential uses the following functions, defined for **all nonnegative real arguments** $u,v$.
$$
\begin{aligned}
L(u,v)&=du(u-\kappa v), & J(u,v)&=du(\kappa v-\varphi u),\\
R(u,v)&=\max(0,L(u,v)), &
B(u,v)&=\max\{R(u,v),\min(J(u,v),.026u^2)\}.
\end{aligned} \tag{16}
$$
In particular $R(0,0)=0$ and $R(u,v)=0$ when $u<v$. These values are used before a period starts activity.

### Stage estimate

At entry to a stage of periods $x\ge y>0$, a balance of $B(x,y)$ suffices to pay for all its orders, including any truncation. At a full end $s=x+y$ it leaves at least
$$
R(s,y)=d(x+y)(x-\varphi y)_+ .
$$

By (14) it suffices to consider the two ordinary charges and the allocation $2cz$. Over the full interval their cost $G$ and allocation $W$ are
$$
\begin{aligned}
G &= y^2/2+F(y,x+y)-F(y,x)
   =3y^2/2-(2y-x)_+^2/2,\\
W &= c((x+y)^2-x^2).
\end{aligned}
$$
Here $x+y\le2x$ and $x+y\ge2y$, so (2) gives the displayed expression even at equality.

The constants have a simple motivation. Consecutive pairs of lengths $(x,y)$ and $(x+y,x)$ would preserve their ratio at $x/y=\varphi$. At this real ratio, the incoming and outgoing reserves vanish, and $W=G$ gives
$$
c=\frac{3-(2-\varphi)^2}{2(2\varphi+1)}=6-\tfrac72\varphi.
$$
The relation $d\kappa=2c-2+\varphi$ then cancels the linear term in $x-\varphi y$ on each side of this ratio. We prove
$$
B(x,y)+W\ge G+R(x+y,y). \tag{17}
$$

If $x\le\varphi y$, the outgoing reserve vanishes. Set $U=1/2+c$ and $V=2-2c$. Since $x\le2y$, we have $W-G=x^2/2-Vxy+Uy^2$. Expansion with $\varphi^2=\varphi+1$ gives
$$
W-G+J(x,y)=(1/2-d\varphi)(x-\varphi y)^2\ge0.
$$
Also
$$
4U(W-G+.026x^2)=(2Uy-Vx)^2+(4U\cdot.526-V^2)x^2\ge0,
$$
because $4(.8368)(.526)-1.3264^2=.00129024>0$. Thus the smaller of the two entrance amounts suffices.

If $x\ge\varphi y$, put $a=x-\varphi y\ge0$ and $h=(x-2y)_+$. Now $R(x,y)=dx(a-y)_+$ and $(2y-x)_+^2=(x-2y)^2-h^2$. Expanding as before,
$$
R(x,y)+W-G-R(x+y,y)
 =\frac{a^2-h^2}{2}-d\bigl(a^2-x(a-y)_+\bigr).
$$
For $h=0$ this is at least $(1/2-d)a^2$. For $h>0$, $a-h=(2-\varphi)y$ and hence $a^2-h^2\ge(2-\varphi)ay$. Also $a(a-y)\le a(a-y)_+\le x(a-y)_+$, so $a^2-x(a-y)_+\le ay$. The difference is at least $((2-\varphi)/2-d)ay\ge0$. This proves (17) for all ratios $x/y$.

For a truncation we use a simple fact about finite sums. If the terms are nondecreasing, each initial sum is at most the larger of zero and the full sum. For a proper initial segment, either the first omitted term is nonpositive and the initial sum is nonpositive, or the remaining terms are positive. In our stage the cost minus allocation per order is
$$
(1-2c)z-x+f(z,y),
$$
which is nondecreasing since $f(z,x)=z-x$ there and $2c<1$. By (17) the full sum is at most $B(x,y)$, giving the claim for each initial segment as well. At a full end we retain the stronger reserve in (17).

## 5. Paying the gaps

Consider a gap beginning at the end $s$ of a full stage. Use $s=0$ for the initial gap. Charge old classes their actual cost $f(z,p)$. For every other active class, called new in this gap, use a modified charge $q(z,p)$. It will dominate the actual cost in cumulative sums starting at its first active order $p$, while keeping simultaneous charges small enough to pay for the next stage.

### Cumulative comparison

Set
$$
\rho=.397,\qquad \sigma=1-\rho=.603,\qquad
\tau=.825,\qquad \varepsilon=\tau-\sigma=.222,
$$
and for $z\ge p$ define
$$
q_0(z,p)=\min(\rho z,z-\tau p),\qquad
q(z,p)=\min(q_0(z,p),p).
$$
In particular $0\le q(z,p)\le\min(\rho z,z-\tau p,p)$. We claim that for any integers $v\ge p>0$,
$$
\sum_{[p,v)}q(z,p)\ \ge\ F(p,v). \tag{18}
$$

First omit the cap $p$ and put $\Psi(t)=t_+^2$. For any real $t$ and $h\ge0$ we have
$$
2h(t-h/2)_+\le \Psi(t)-\Psi(t-h).
$$
If $t\le h/2$ this follows by monotonicity of $\Psi$. Otherwise $\Psi(t)=t^2$ and $\Psi(t-h)\le(t-h)^2$. The discount from the rate $\rho z$ is $\rho z-q_0(z,p)=(\tau p-\sigma z)_+$. Substituting $t=\tau p-\sigma j$ and $h=\sigma$ at each order and telescoping gives
$$
2\sigma\sum_{[p,v)}(\rho z-q_0(z,p))
\le \Psi(\varepsilon p)-\Psi(\tau p-\sigma v)\le\varepsilon^2p^2.
$$
At $v\ge2p$, equations (1) and (2) now give
$$
\begin{aligned}
2\rho\sigma\left(\sum_{[p,v)}q_0(z,p)-F(p,v)\right)
&\ge \rho^2\sigma(v^2-p^2)-\rho\varepsilon^2p^2
       -2\rho\sigma pv+3\rho\sigma p^2\\
&=\sigma(\rho v-p)^2+
  \bigl(\sigma(3\rho-\rho^2-1)-\rho\varepsilon^2\bigr)p^2\ge0.
\end{aligned}
$$
The last coefficient is $569025/10^9$. On $[p,2p)$ the deficit
$$
f(z,p)-q_0(z,p)=\max(\sigma z-p,(\tau-1)p)
$$
is nondecreasing. Its full sum is nonpositive by the calculation at $2p$. The initial-sum observation from §4 handles every $v$ between $p$ and $2p$.

Finally, $q_0(z,p)$ is nondecreasing in $z$. The cap leaves an initial segment unchanged and on every subsequent step charges $p\ge f(z,p)$. This proves (18), including the case of an empty interval. In particular, comparison holds when a new class expires before the gap ends. For any initial segment of the gap, each new class present in that segment is charged on $[p,\min(e_P,v))$, where $v$ is the segment endpoint, since $p\ge s$. Thus summing (18) supplies the required upper bound on total actual cost. No comparison of $q$ with $f$ at an isolated order is assumed.

### Slack at each order

Write $\delta_j$ for the allocation $2cb(j)z_j$ minus the modified charges just described, retaining actual charges for old classes. Put $z=z_j$ and $b=b(j)$ for the current order. We have
$$
\begin{aligned}
\delta_j&\ge .052 z &&\text{always},\\
\delta_j&\ge .172 z &&\text{if }5z\le6s,\\
\delta_j&\ge .112 z &&\text{if }10z\le13s .
\end{aligned} \tag{19}
$$

In fact at $b=1$ there is at most one charge and it is at most $z/2$, leaving $(2c-1/2)z>.173z$. Otherwise $b\ge2$ since $b$ is an integer. Keep up to three charges, including all present old classes and, when specified below, one distinguished class. Take three of the charges just defined, padding with zeros if necessary. The remaining at most $b-2$ charges are at most $z/2$ each and fit inside $2cz(b-2)$. It suffices to compare the three retained charges with $4cz$.

If both old classes are present, their charges sum to at most their period sum $s$, and the third costs at most $z-\tau s$. Together this gives at most $1.175z$ since $s\le z$. If at most one old class is present, the retained charges cost at most
$$
z/2+2\min(\rho z,z-\tau s).
$$
The bound holds also when all classes are new or some slots are empty. Using $\rho z$ gives $1.294z$. Using $z-\tau s$ gives at most $1.125z$ when $5z\le6s$, and at most $(16/13)z$ when $10z\le13s$. Subtracting from $4cz>1.3472z$ proves (19).

### The low branch of the reserve

Suppose the next stage has periods $X\ge Y$ and begins at $X$. If the periods tie, fix either defining class as the one of period $Y$. We claim that for every $s\le j<X$,
$$
R(j+1,Y)\le R(j,Y)+\delta_j. \tag{20}
$$
When $L(j+1,Y)\le0$ the claim follows from (19). Otherwise $j+1>\kappa Y>5Y/2$. By integrality, $2j+1\ge5Y$, so $Y\le .4z$ and $j\ge Y$. The distinguished class of period $Y$ is active at the first pair order of its stage, which is at least $X$. It is therefore active at $j$ as well, by contiguity. This argument handles a new class even though it need not be present at the beginning of the gap.

Its charge is at most $Y$. It suffices to prove
$$
\delta_j\ge 2dz-d\kappa Y=L(j+1,Y)-L(j,Y). \tag{21}
$$
By (15) the required increment is at most $.224z-.29Y$. If the distinguished class is new, every old charge is at most $s\le Y\le .4z$. Every new charge costs at most $\rho z<.4z$. Thus whenever the distinguished class is new or is the only old class present, the three retained charges cost at most $Y+.8z$. This gives
$$
\delta_j\ge(4c-.8)z-Y\ge .224z-.29Y,
$$
because $.3232z\ge .71Y$ for $Y\le .4z$. The same bound holds at $b=1$ since then $\delta_j\ge2cz-Y$ and $2c\le.8$.

In the remaining case both old classes are present and $Y$ is one of their periods. The two old costs sum to at most $s$ and also to at most
$$
Y+z-(s-Y)=z-s+2Y.
$$
Averaging gives another upper bound $z/2+Y$. Taking weights $\tau,1-\tau$ on $s,z/2+Y$ respectively, and adding the third charge, gives the upper bound
$$
\tau s+(1-\tau)(z/2+Y)+z-\tau s
=1.0875z+.175Y.
$$
The remaining amount is at least $.2597z-.175Y\ge.224z-.29Y$. This proves (21), hence (20) since $R(j,Y)\ge L(j,Y)$ and in this case $R(j+1,Y)=L(j+1,Y)$.

## 6. Transfer between stages

Write $s-y\ge y$ for the periods of the preceding full stage, if there is one. In the initial gap put $s=y=0$. Suppose the balance at $s$ is at least $R(s,y)$. If no stage follows, (18) and (19) suffice until $H$. Otherwise we prove that the balance at the next stage start $X$ is at least $B(X,Y)$. In view of (18), it suffices to show
$$
R(s,y)+\sum_{j=s}^{X-1} \delta_j\ge B(X,Y). \tag{22}
$$

The next smaller period $Y$ is at least $y$. Indeed a surviving old class has period $y$ or $s-y$, and every new class of the next pair has period at least $s$ by (7) applied at the preceding first pair order. In the initial gap the assertion is automatic. Thus $R(s,Y)\le R(s,y)$. Telescoping (20) proves that the left side of (22) covers $R(X,Y)$. We compare the same balance with $\min(J(X,Y),.026X^2)$, since (16) takes the maximum of the two requirements.

**When the class of period $Y$ is old**, $Y\le s-y$, so $J(s,Y)\le L(s,y)$ by $\kappa-\varphi=1$. Moreover
$$
J(s,Y)-J(X,Y)
=d(X-s)\bigl(\varphi(X+s)-\kappa Y\bigr)\ge0
$$
since $X\ge s\ge Y$ and $2\varphi\ge\kappa$. The incoming reserve already suffices.

**When the class of period $Y$ is new**, $X\ge Y\ge s$. Both next classes are new because either old period is strictly less than $s$. By (7), at most one of the two different new classes can have period less than $s+y$. Thus
$$
X\ge s+y, \tag{23}
$$
also true with $s=y=0$. Here we prove that the left side of (22) covers $.026X^2$.

The first line of (19) contributes at least $.026(X^2-s^2)$ by (1), enough when $s=0$. For $s>0$ we have $s\ge2$ since it is a sum of two positive periods. If $5X\le6s$, (23) gives $5y\le s$ and hence
$$
R(s,y)\ge d(1-\kappa/5)s^2>.026s^2
$$
by (15). It remains to treat $5X>6s$.

Set $I=\lfloor(12s+5)/10\rfloor$, so $s\le I\le X$ and $I-1/2\le6s/5<I+1/2$. Every midpoint in $[s,I)$ satisfies $5z\le6s$. The second line of (19) thus gives at least
$$
(.172-.052)\sum_{[s,I)}z=.060(I^2-s^2)
$$
above the first-line estimate. If $5I\ge6s$, this is at least $.0264s^2$. If $5I<6s$, then $I<X$ and $10I+5\le13s$. Indeed integrality gives $10I+5\le12s+3$, sufficient when $s\ge3$, and for $s=2$ we have $I=2$. The third line of (19) at $j=I$ now gives an additional $.060(I+1/2)$ above the first-line estimate. Together the excess is at least
$$
.060(I^2-s^2+I+1/2)
=.060\bigl((I+1/2)^2-s^2+1/4\bigr)\ge .0264s^2 .
$$
Thus (22) holds in every case.

Starting with zero balance at order zero, apply (22) through the gaps and (17) through the full stages. A final partial stage is covered by the initial-sum bound in §4, and a final gap by (18)–(19). These arguments allow empty gaps, no stages, and $H=0$. The actual charges are dominated on each entire interval, so the final balance is nonnegative. By (13), this proves (12).

## 7. The remaining orders and the final square

Assume $D\le N/3$, so $A\ge2D\ge2H$. We will bound the cost at orders $j\ge H$ by $F(t,A)$ for some integer $0\le t\le D$. A class contributes to this tail precisely when $e_P>H$, which is the visibility condition at $H$. In particular, the class may start activity **after** $H$. For example, in $01010101$ we have $C(0)=1$, $C(1)=C(2)=2$ and $H=1$. The alternating class is already visible there, but only becomes active at order two.

If $b(H)<0$ there are no such classes by §2. If $b(H)=0$ there is at most one, with period $p\le D$. When none exists take $t=0$. For a sole class put $j_0=\max(H,p)$. Then $j_0<e_P$ and
$$
0< e_P-j_0\le T(j_0)\le(A-j_0)_+
$$
by (9). Hence $e_P\le A$, and extending the sum of its charges to $[p,A)$ gives the claimed bound with $t=p$.

In the remaining case $b(H)=1$ and there are two active classes whose periods sum to at most $H$. By (7) no other class is visible at $H$. Both classes are already active there. Let $K\le E$ be their exclusive endpoints and $p$ the period of the class ending at $E$, breaking a tie arbitrarily. From (9),
$$
K+E-2H=T(H)\le A-H,\qquad
E\le A+H-K,\qquad 2K\le A+H.
$$
While both are present their total charge is at most $H$ per step. All tail costs together are therefore at most
$$
H(K-H)+\sum_{[K,A+H-K)} f(z,p). \tag{24}
$$

If $2p\le H$, expression (24) is at most
$$
H(K-H)+\tfrac H2(A+H-2K)
=\tfrac H2(A-H)\le HA-\tfrac32H^2=F(H,A),
$$
using $A\ge2H$. Take $t=H$. Otherwise $H/2\le p\le H$. Reflect each midpoint $z$ of $[H,K)$ to $z'=A+H-z$ in $[A+H-K,A)$. This is a bijection because the corresponding index is $A+H-1-j$. At each such pair,
$$
f(z,p)+f(z',p)=\min(2p,z,z',A+H-2p)\ge H,
$$
since $z,z'\ge H$ and $A\ge2H$. These two outside intervals pay at least $H(K-H)$, and the middle interval remains unchanged. Thus (24) is at most the charge on $[H,A)$ and hence at most $F(p,A)$. Take $t=p$. This comparison includes equal endpoints and an empty middle interval.

Combining this conclusion with (12) and using $A\ge2t$, we have
$$
\mathcal F\le cD^2+t(N-D)-\tfrac32t^2,
\qquad 0\le t\le D\le N/3. \tag{25}
$$
For fixed $t$ the right side is convex in $D$, so it suffices to bound it at $D=t$ and $D=N/3$. Explicitly, the part depending on $D$ is $g(D)=cD^2-tD$. If $c(D+t)\le t$ then $g(D)-g(t)=(D-t)(c(D+t)-t)\le0$. Otherwise $c(D+N/3)\ge t$ and $g(D)-g(N/3)=(D-N/3)(c(D+N/3)-t)\le0$.

At $D=t$ the difference from the target is the square
$$
\gamma N^2-Nt+(5/2-c)t^2
=\gamma\bigl(N-7(\varphi-1)t\bigr)^2\ge0 .
$$
At $D=N/3$ the right side of (25) is
$$
(c/9+2/27)N^2-\tfrac32(t-2N/9)^2\le\gamma N^2
$$
because $.337/9+2/27<.112<\gamma$. Thus $\mathcal F\le\gamma N^2$ also for $D\le N/3$. Together with (11) and (6), this proves
$$
\operatorname{RP}(w)\le
\frac{\varphi}{14}(n+1)^2+\frac{n-C(1)}{2}
\le\frac{\varphi}{14}(n+1)^2+\frac n2 .
$$
The proof uses only the letters occurring in $w$, with no restriction on the size of the ambient alphabet. $\square$
