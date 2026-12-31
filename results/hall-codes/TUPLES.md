# Counting compatible lists and the largest families

Fix a subset $0\in A$ of a finite abelian group $G$ of order $n$.
Use the [joint test](JOINT.md). For $q\ge1$ let $U_q$ count ordered
$q$-tuples of normalized complements that some single series counts.
Repetition is allowed. Even at $q=1$, this counts the *union* of the
families, with each code counted once.

**Theorem.** From the subgroup lattice with its orders and the
cardinalities $|A_H|$ one can compute all of the following without
listing any complements or any series.

* $U_q$ for a given $q\ge1$.
* The maximum family size and the number of distinct families of that
  size, both zero if no series exists. By [maximality](MAXIMAL.md)
  and [the lift classification](LIFTS.md), this number also counts
  the maximizing series.

The first algorithm takes time polynomial in $n$, the number of
subgroups and $q$. The second is polynomial in the first two parameters
alone. In particular both are polynomial for an explicitly given cyclic
group, with $q$ in unary for the first. The algorithms also apply to
tiles lying in proper subgroups.

## The tables

Use the Möbius function $\mu$ of the subgroup lattice, defined by
$\mu(H,H)=1$ and $\sum_{H\le I\le J}\mu(H,I)=0$ for $H<J$.
For each $H\le K\le G$ count tuples in $G/H$ with the following
properties. Each member complements $A_H$, contains zero and lies in
$K/H$. The tuple can be reduced to $K$ by removing either tile periods
inside $K$ or common periods of the entire tuple. Intermediate groups
stay between $H$ and $K$. At $K$ the tile must fill $G/K$ and all
projected codes must be singletons. Write $F_q(H,K)$ for this count.

Use zero if $A+K\ne G$ or $s_H=|G/H|/|A_H|$ is not an integer.
In the remaining cases use
$$
\begin{aligned}
 F_q(K,K)&=1,\\
 F_q(H,K)&=[T:H]^{q(s_H-1)}F_q(T,K)
             &&(T=P(H)\cap K>H),\\
 F_q(H,K)&=-\!\!\sum_{\substack{H<I\le K\\ |A_I|=|A_H|}}
                  \mu(H,I)F_q(I,K)
             &&(T=H<K).
\end{aligned}                                                     \tag{1}
$$
When $A=G$, $U_q=1$. Otherwise
$$
               U_q=-\sum_{K<G}\mu(K,G)F_q(0,K).                 \tag{2}
$$
For generating $A$ one may instead use $U_q=F_q(0,G)$.

Indeed, at any starting subgroup each permitted reduction projects all
pairs to tilings. Monotonicity of the two period operators with the
tile periods intersected with $K$ shows that any complete run reaches
the same subgroup. In particular we can take $T$ first whenever larger
than $H$. Each projected code has $[T:H]^{s_H-1}$ independent lifts
through zero, all within $K/H$, since $T\le K$ and $s_T=s_H$.
This gives the second line. If $T=H<K$, any successful tuple has a
common period subgroup $J>H$ inside $K$. Sum $-\mu(H,I)$ over
$H<I\le J$ to count it once. For a given $I$ a tuple with those
periods is impossible unless projection of the tile is injective.
When it is injective, projection and full inverse image give inverse
bijections with the successful tuples at $I$. This proves (1).

For (2), fix a tuple with union spanning $S$. For every $K\ge S$,
the event counted by $F_q(0,K)$ is equivalent to the unrestricted
common period reductions reaching $G$. One direction appends the tile
period $K\to G$ if necessary. Conversely, at a terminal $H\le K$
of the capped procedure, $P(H)\cap K=H$ and $Q(H)=H$. The identity
$(B+P(H))\cap K=B+H$ shows that $P(H)$ is an unrestricted common
fixed point, by the argument in [the joint test](JOINT.md) with $K$
in place of $S$. Thus $P(H)=G$, whence $H=K$. The assumptions also
give $A+K=G$. The tuple therefore contributes to (2) exactly once if
it is successful and $S<G$, by
$-\sum_{S\le K<G}\mu(K,G)=1$ for $S<G$. This is precisely
compatibility. For a generating tile the span test can be omitted.

## Computing the highest term without cancellation

At every entry, including the answer, whether an ordered tuple succeeds
depends only on its set of distinct members. Success passes to nonempty sublists.
For an entry of (1) one can simply replay the same reductions. For
$U_q$ one can keep the same series. Thus each count is the size of a
union of $q$-fold powers of fixed finite sets. If the largest such
sets have size $w>0$ and there are $c$ distinct ones of that size,
the count has the form
$$
                     c\,w^q+O((w-1)^q).                         \tag{3}
$$
Indeed distinct largest sets have intersections of size at most $w-1$,
and all smaller sets satisfy the same bound. For $w=1$ the formula
is exact. Use the pair $(0,0)$ for an identically zero count.

Evaluate (1) and (2) directly with these pairs. An initial one gives
$(1,1)$. Multiplication by $d^q$ replaces $w$ by $dw$. In either
signed sum take the largest nonzero base among the summands with
nonzero Möbius coefficient, and add their signed coefficients at that
base. If no such base exists return $(0,0)$.

**The signed leading coefficient is always positive when a base
exists.** In (1) every contributing tuple at $I$ lifts by full inverse
image to a successful tuple at $H$, injectively. In (2) every tuple
in a contributing proper $K$ is compatible. Thus in both cases the
result dominates each individual child count for every $q$, before
multiplication by its Möbius coefficient. This holds even for a
negative coefficient. Divide by the
largest base to the power $q$ and let $q$ increase. By (3) the limit
is the specified signed sum and is at least one. This proves the
algorithm without needing large values of $q$. At the answer any
maximal successful set is exactly one of the inclusion-maximal
series families, so the pair has the asserted interpretation.

## Size of the computation

Write $L$ for the number of subgroups. There are at most $L^2$
entries, each using at most $L$ subgroups. One can form $\mu$ by the
same order of arithmetic work. The tests for $I\le P(H)$ when $H\le I$
are $|A_H|=[I:H]|A_I|$, by counting each fiber. Thus $P(H)$ itself
is the largest such $I$. All inputs to (1) are available as stated.

Möbius coefficients have at most $O(L+1)$ bits by the signed chain
formula, since each chain is determined by its set of vertices.
Counts have at most $nq+1$ bits. A partial signed sum has magnitude
at most $L2^L2^{nq}$, and an intermediate period factor
has at most $O(nq\log(2n))$ bits. For the pair algorithm $w\le2^n$.
At an addition, $c$ grows by a factor of at most $L$ times the largest
absolute Möbius coefficient relative to the largest input $c$. There
are at most $L+1$ successive additions along a dependency path.
These bounds include intermediate signed sums. In a cyclic group
$L$ is the divisor count of $n$, and all lattice operations are
operations on divisors.
