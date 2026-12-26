# The sharp correlation gap under nonnegative pairwise covariance

## Question and answer

Arjun Ramachandra, [*Dimension Dependent Correlation Gap Bounds under Restricted Independence*](https://arxiv.org/pdf/2609.02659v1#page=28), §5, p. 28, ends by “suggesting that the 4/3 bound may continue to hold under positive correlations.” The paper describes an enlargement of the pairwise independent feasible set. We interpret this as replacing each joint inclusion equality by a lower bound at the product of the marginals. The closing suggestion is informal and unnumbered.

**Yes.** The sharp constant is $4/3$ in every dimension $n\ge2$. This holds even for all nonnegative monotone set functions, including functions that fail submodularity. The same constant holds if one imposes the product lower bound on *every* joint inclusion probability. The proof constructs one law that works simultaneously for every such objective relative to the given input law. The same construction makes every two inclusion events positively correlated. Theorem 2 characterizes equality at the universal constant for the first two problems.

The [earlier conjecture on exact pairwise independence](https://arxiv.org/abs/2209.08563) fails already in [dimension five](https://arxiv.org/abs/2606.19663). The distinction matters because the present method allows the pair probabilities to increase. [Natarajan, Padmanabhan and Ramachandra, §4.2, equations (4.7) and (4.10)](https://arxiv.org/pdf/2312.04890v1#page=15) study the binary restrictions below in the context of extremal expectations, including mixtures of conditional comonotone laws. Our aim is a uniform comparison to any given unrestricted input.

## 1. A coupling and its sharp bound

Let $N$ be a nonempty finite set, $p\in[0,1]^N$, and $f:2^N\to[0,\infty)$ increasing under inclusion. Write $M$ for the maximum of $\mathbb E f(S)$ over laws with $\Pr(i\in S)=p_i$. Define $P$ by adding
$$
  \Pr(i,j\in S)\ge p_i p_j\qquad(i\ne j),
$$
and $Q$ by imposing instead
$$
  \Pr(A\subseteq S)\ge\prod_{i\in A}p_i\qquad(A\subseteq N).
$$
For a further restriction write $R(A)=\Pr(A\subseteq S)$ and let $C$ be the maximum subject to
$$
 R(A\cup B)\ge R(A)R(B)\qquad (A,B\subseteq N).
$$
This is setwise positive upper orthant dependence for indicator variables, in the terminology of [Finner and Roters, §2, equation (2)](https://docserv.uni-duesseldorf.de/servlets/DerivateServlet/Derivate-73684/Finner_On%20positive.pdf#page=3). The partition formulation follows by iteration. Conversely use two disjoint blocks, with unused coordinates unrestricted, then replace $B$ by $B\setminus A$ and use $R(B\setminus A)\ge R(B)$ to handle overlaps. In particular $C\le Q$. All maxima exist by compactness, and the independent law is feasible. Ratios below assume $M>0$.

**Theorem 1.** Put $v=\max_i p_i(1-p_i)$. Then
$$
 (1-v)M\ \le\ C\ \le\ Q\ \le\ P\ \le\ M .
$$
Every $v\in[0,1/4]$ gives a sharp bound, already for a two-element submodular example.

**Proof.** Take any input $S$ with the given marginals. Choose $v\le d\le1/4$, put $c=1-d$, and take $U$ uniform on $(0,1)$ independent of $S$. For $0\le t<c$ set $a(t)=dt/(1-t)$. Form $T$ by the rules

* If $p_i<c$, include $i$ when $U\le a(p_i)$ or when both $U\le c$ and $i\in S$.
* If $p_i\ge c$, include $i$ when $U\le p_i$.

The function $a$ is nondecreasing and $0\le a(t)\le c$ on its domain. For $t=p_i<c$, the inclusion probability is
$$
 a(t)+(c-a(t))t=ct+(1-t)a(t)=t.
$$
The other marginals are immediate. On $U\le c$ we have $S\subseteq T$, so even conditionally on $S$,
$$
 \mathbb E[f(T)\mid S]\ \ge\ c f(S).
$$

For a set $A$ of size at least two, let $p\le q$ be its two smallest marginals, counted with multiplicity. If $q\ge c$, inclusion of the first element guarantees inclusion of the rest, giving joint probability $p$. If $q<c$, then on $U\le a(q)$ every element except possibly the first is included. Thus
$$
 \Pr(A\subseteq T)
 \ \ge\ a(p)+p(a(q)-a(p))
 =p\frac{d}{1-q}\ \ge\ pq\ \ge\prod_{i\in A}p_i .
$$
Here $d\ge q(1-q)$.

**Two inclusion events.** To see why the construction also works for $C$, take nonempty $A,B$ with smallest marginal $p$ on $A$ and $q$ on $B$, ordering them so $p\le q$. Put
$$
 l(t)=\begin{cases}dt/(1-t)&t<c,\\ t&t\ge c,\end{cases}\qquad
 h(t)=\max(t,c),\qquad l=l(p),\quad h=h(p),\quad z=l(q).
$$
The conditional membership thresholds are $h(p_i)$ or $l(p_i)$ according as the input contains $i$ or omits it. Both threshold functions are nondecreasing. We have
$$
 p h+(1-p)l=p,\qquad
 p\min(h,z)+(1-p)l\ge pq.
$$
For the second inequality, the left side is $p$ if $q\ge c$ and $pd/(1-q)$ otherwise. Conditional on the input, let $X$ and $Y$ be the inclusion probabilities for $A$ and $A\cup B$. The events are determined by one common threshold, so
$$
 l\le X\le h,\qquad \min(X,z)\le Y,\qquad \mathbb E X\le p.
$$
If $l\ge pq$ then $Y\ge l\ge q\mathbb E X$. Otherwise $p>l$ and
$$
 (p-l)Y\ge (pq-l)X+(1-q)pl.
$$
Indeed the right side is a lower bound on $(p-l)\min(X,z)$ at both endpoints $X=l,h$, hence everywhere between by concavity. At $l$ there is equality, and at $h$ substitute $p-l=p(h-l)$ and use the second threshold inequality. Averaging and subtracting $(p-l)q\mathbb E X$ leaves at least $(1-q)l(p-\mathbb E X)\ge0$. Thus $\mathbb E Y\ge q\mathbb E X\ge R(B)R(A)$ in the output law, also valid if an index set is empty by direct equality.

Taking $d=v$ and a maximizing input proves the inequalities. For an input supported on $m$ sets the construction needs at most $m(n+2)$ atoms, by cutting the unit interval at $c$ and one threshold per coordinate. One can take $m\le n+1$ by choosing a vertex of the unrestricted probability polytope, which has at most $n+1$ independent equality constraints.

For sharpness take $p_1=t,\ p_2=1-t$ and $f(A)=\mathbf 1\{A\ne\varnothing\}$. A random singleton gives $M=1$. Under the pair constraints the union probability is at most $1-t(1-t)$, attained by independence. This realizes each $v=t(1-t)$. For $t=1/2$ the ratio is $4/3$. Extra coordinates can be fixed at zero and ignored by the objective. In dimension one the ratio is one. $\square$

For strictly positive covariance on every pair of nonconstant coordinates the same answer applies to **suprema**. Mix any feasible law for $P$ with arbitrarily little of the nested law $\{i:U\le p_i\}$. Its pair probabilities $\min(p_i,p_j)$ strictly exceed the products on those pairs. In the two-element example with $0<t<1$ the strict supremum is unattained. At $t=0,1$ the restriction is vacuous. Constant coordinates cannot have strictly positive covariance.

## 2. All equality cases

Fix coordinates of marginal zero or one at their forced values, restrict $f$ accordingly, and relabel the remaining set $N$. Suppose $M>0$. Write $H=\{h:p_h=1/2\}$, $F=f(N)$, and $x_i(A)=\mathbf 1\{i\in A\}$.

**Theorem 2.** Equalities $P=3M/4$ and $Q=3M/4$ are equivalent. They hold if and only if both conditions below hold.

1. There exists a law with the prescribed marginals supported on sets $A$ with $f(A)=F$.
2. There are nonnegative numbers $b_h$ and $w_{hi}$ for $h\in H,\ i\ne h,\ p_i\le1/2$, with unspecified weights zero, such that
$$
 \sum_h b_h=F,\qquad
 \sum_i p_i w_{hi}=b_h/2\quad(h\in H),
$$
and for every $A\subseteq N$,
$$
 f(A)\le
 \sum_{h\in H}\left[b_h x_h(A)+(1-x_h(A))\sum_i w_{hi}x_i(A)\right]. \tag{1}
$$

In particular at least one marginal must be $1/2$. A single such marginal suffices in examples. Take $p=(1/2,1/4,1/4)$ and the nonempty-set indicator. Use the singleton law, $b_1=1$, $w_{12}=w_{13}=1$.

**Sufficiency.** The first condition gives $M=F$. For any pairwise feasible law,
$\mathbb E[(1-x_h)x_i]\le p_i/2$ for $i\ne h$. Taking expectations in (1) bounds $P$ by $\sum_h(b_h/2+b_h/4)=3F/4$. Apply Theorem 1.

**Necessity.** Suppose $P=3M/4$. The reduced ground set is nonempty, since otherwise $P=M$. Apply the coupling with $d=1/4$ to an optimizer $S$ for $M$. The output $T$ optimizes $P$. Equality in the expectation bound forces $f(T)=f(S)$ almost surely on $U\le3/4$, and $f(T)=0$ on the complementary event. All remaining marginals are interior. For every input atom, sufficiently small $U$ gives $T=N$, and sufficiently large $U$ gives $T=\varnothing$. Hence every input atom has value $F=M$, and $f(\varnothing)=0$.

The finite linear program for $P$ has variables equal to the probabilities of all sets. Its dual minimizes
$$
 \beta+\sum_i l_i p_i-\sum_{i<j}z_{ij}p_i p_j
$$
over free $\beta,l_i$ and $z_{ij}\ge0$, subject to the pointwise majorization
$$
 g(A)=\beta+\sum_i l_i x_i(A)-\sum_{i<j} z_{ij} x_i(A)x_j(A)\ \ge\ f(A).
$$
Fix a dual optimum by finite LP duality and use symmetric notation $z_{ji}=z_{ij}$, $z_{ii}=0$. Complementary slackness gives $g=f$ on the support of $T$, in particular $\beta=0$ and $g(N)=F$. It also gives $z_{ij}=0$ unless the output pair constraint is tight. The singleton inequalities imply $l_i\ge0$.

For a pair with $p=p_i\le q=p_j$, $q\ge3/4$ gives strict slack since $p>pq$. For $q<3/4$ the exact pair probability is
$$
 \frac{p}{4(1-q)}+\left(\frac34-a(q)\right)\Pr(i,j\in S).
$$
The first term is at least $pq$ with equality only for $q=1/2$. The second has strictly positive coefficient. Thus every positive edge $z_{ij}$ has a half-marginal endpoint, its other endpoint has marginal at most one half, and its endpoints never occur together in $S$. Two half-marginal endpoints of such an edge are complementary in $S$.

Fix any input atom $B$, and put $D=\{i:p_i>1/2\}$. For $U$ just below $1/4$, the output is $B\cup H\cup D$. For $U$ just above $1/4$, it is $B\cup D$. Both intervals have positive length because the ground set is finite and $a(1/2)=1/4$. Both sets have $g=f=F$. Elements of $D$ have no incident edges and nonnegative linear coefficients. Removing the added elements of $D$ cannot increase $g$, and every superset of $B$ has value $F$. Therefore
$$
 g(B)=g(B\cup H)=g(N)=F .
$$
Outside $H$ there are no edges between vertices. Starting at $B\cup H$, adding a missing $i$ has increment $l_i-\sum_{h\in H}z_{ih}\ge0$ because $g\ge f=F$ there. These increments sum to zero by $g(N)=F$. Every $i\notin H$ is missing from some input atom, so
$$
 l_i=\sum_{h\in H} z_{ih}\qquad (i\notin H). \tag{2}
$$

For $h\in H$ put $r_h=l_h-\sum_{k\in H}z_{hk}$. When $h\notin B$, every half-marginal neighbor of $h$ is in $B$. Consequently
$$
 0\le g(B\cup\{h\})-g(B)
 =r_h-\sum_{i\notin H}z_{hi}x_i(B).
$$
In particular $r_h\ge0$. Using (2), expand
$$
 g(A)=\sum_{h\in H}\left[r_hx_h+(1-x_h)\sum_{i\notin H}z_{hi}x_i\right]
       +\sum_{h<k,\ h,k\in H}z_{hk}\max(x_h,x_k).
$$
On $B$ each bracket is at most $r_h$, and each edge term is at most $z_{hk}$. All these upper bounds are attained at $N$. Since $g(B)=g(N)$, every bracket attains its bound on every input atom. Hence the sum of outside neighbor weights present equals $r_h$ when $h$ is absent, and zero when $h$ is present by disjointness. Averaging gives $\sum_{i\notin H}p_i z_{hi}=r_h/2$.

Start with $b_h=r_h,\ w_{hi}=z_{hi}$ for $i\notin H$. Orient each edge within $H$ arbitrarily, say $h\to k$, add $z_{hk}$ to $b_h$, and put $w_{hk}=z_{hk}$. This preserves the balance equations because $p_k=1/2$. The identity $\max(x_h,x_k)=x_h+(1-x_h)x_k$ puts $g$ in precisely the form (1), with $\sum_h b_h=g(N)=F$. This proves necessity. $\square$

**Equivalence for $Q$.** If $P=3M/4$, the bounds in Theorem 1 give $Q=3M/4$. Conversely, if $Q=3M/4$, the same coupling with $d=1/4$ from an optimizer of $M$ is optimal for $Q$. With deterministic coordinates removed, every constraint of order at least three has strict slack, since the product of all its marginals is strictly less than the product of its two smallest. If $P>Q$, mixing a sufficiently small positive amount of an optimizer of $P$ into the output would preserve all finitely many strict inequalities as well as the pair constraints, and improve $Q$. This is impossible. $\square$

The equivalence concerns attainment of the worst ratio. For instance, with three half marginals the law uniform on $000,110,101,011$ has pairwise independence but violates the triple constraint. For $f(S)=\min(|S|,2)$ the expectation is $3/2-\Pr(111)$. Thus $P=M=3/2$ whereas $Q=11/8$, attained by independence.

The [nonlinear equality argument](EQUALITY.md) treats $C$, for which the constraints involve products of inclusion probabilities that can both change upon mixing. For nonnegative monotone submodular functions equality still has exactly the same certificate. A five-coordinate example shows that for general increasing functions one can have $C=3M/4<Q$.

The [full association theorem](ASSOCIATION.md) treats the alternative interpretation involving every two increasing functions. It gives the sharp dimension-dependent constant in this different problem.
