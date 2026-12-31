# Maximal families and divisibility

Use the [subgroup series](GREEDY.md) of a nonempty subset $A$ of
a finite abelian group $G$. We may translate $A$ to contain zero.
This changes no complements, projection tests or period groups.

For a series $s$ let $\mathcal F(s)$ be the family of normalized
complements counted by it, and $w(s)$ the product bound. Call a
series **reduced** if it uses the full period group at each stage,
including the initial one, and each injection kernel is minimal
under inclusion among the [local choices](COMPARISON.md), with
no requirement that those choices can be continued.

**Theorem.** Suppose $A$ generates $G$ and contains zero.

* The reduced series give exactly the inclusion-maximal families
  $\mathcal F(s)$, each exactly once.
* Every series $s$ extends in the sense of family inclusion to a
  reduced series $r$ with $w(s)\mid w(r)$. If $s$ is not reduced,
  the inclusion is strict. In that case $w(r)/w(s)$ is a nonempty
  product of integers
  $$
                   c^{(d-1)e},\qquad
   c,d>1,\quad c\mid |A|,\quad de\mid |G|/|A|,\quad e\ge1.       \tag{1}
  $$
  In a cyclic group the factors can be chosen with $\gcd(c,d)=1$.

**Corollary.** For *any* nonempty $A$, if a sharp series exists,
every series bound divides the exact number of normalized complements.
Every different series has ratio of exact count to bound of the
form above. In particular if $p$ and $q$ are the smallest primes
dividing $|A|$ and $|G|/|A|$ respectively, the ratio is at least
$p^{q-1}$. In a cyclic group one may take the minimum of $p^{q-1}$
over **distinct** primes $p\mid |A|,\ q\mid |G|/|A|$. If no pair
is available there is no different series.

## Recognizing membership

Represent subsets of quotients by inverse images. For a normalized
complement $B$ in $G$ the exact test is
$$
 B\in\mathcal F(s)\quad\Longleftrightarrow\quad
 B+H_{i-1}=B+K_i\quad\text{for every injection in }s.           \tag{2}
$$
Indeed period steps project every complement, and reversing them
allows all sections through zero. Injections retain exactly the
invariant complements. Starting with $B$ gives the test, and
every legal choice at any later step lifts back through all the
earlier steps. The independent section counts give
$|\mathcal F(s)|=w(s)>0$.

## Each exchange enlarges the family

Apply the [exchange argument](COMPARISON.md) to the last
incomplete period step or, when all periods are full, to a
nonminimal injection kernel. In either exchange we move from
a subgroup $H$ to a strictly larger period $T\le P(H)$ before
an injection to $K>H$, replacing that injection by one from
$T$ to $S=K+T$. In the insertion case we first split the old
injection from $E$ to $K$ at $E<H<K$. The old equality
$B+E=B+K$ already implies $B+E=B+H=B+K$. In both cases
$B+H=B+K$ implies $B+T=B+S$ by adding $T$. If the new
injection merges with a following injection, the required
equality follows by transitivity. All other tests are unchanged.
Thus (2) persists for every old code.

Write $c=[T:H]$, $d=[K:H]$ and $e=s_S$. The exact factor
calculation gives the multiplier $c^{(d-1)e}>1$, so the
inclusion is strict. The number of tile points is unchanged at
injections and divided by the corresponding index at periods.
Complement sizes behave in the reverse roles. Consequently
$c$ divides $|A_H|$ and hence $|A|$, while $de=s_H$ divides
$|G|/|A|$. In the cyclic case the subgroups $T/H$ and $K/H$
meet trivially, so their orders are coprime. Iteration must
end, since family sizes strictly increase and the set of codes
is finite. This proves the second assertion.

## Different reduced series give incomparable families

Consider reduced series with $\mathcal F(s)\subseteq\mathcal F(r)$.
Their initial full periods agree. Project both families to the
quotient by the current common stage $H$. Until the first
difference the projections are precisely the respective tail
families, by the lifting observation after (2).

If $H=G$ both series end. Otherwise let $K$ be the next
injection kernel in $s$. The common period group of its projected
family, pulled back to $G$, is **exactly** $K$. Containment of
$K$ is (2). For the other inclusion, fix even one allowed code
after the next strict period step $K<L$. All its sections through
zero modulo $K$ occur. For each $x\notin K$ some section misses
$x+K$. Over the zero label this is automatic, and over any other
occupied label one may choose a different lift. Thus $x$ is not
a common period. This argument applies to the tail family even
if it misses some of the codes on its quotient.

Family inclusion reverses common-period inclusion. The next
kernel of $r$ is therefore contained in $K$. The two kernels
satisfy the same local tests at $H$, so minimality forces them
to agree. Both take the full next period. Induction proves
$s=r$. Together with strict enlargement this gives the first
assertion, including uniqueness of the series representing a
maximal family.

## Why a sharp series forces generation

Suppose $0\in A\subseteq D$ for some proper subgroup $D<G$.
For $H\le D$ one has $P(H)\le D$, since $A+H$ contains zero
and is contained in $D$. In the [sharpness test](GREEDY.md)
consider a successful injection $H<K=J(H)<P(K)$ from such an
$H$. We show $K\le D$.

There is a normalized complement modulo $H$, since otherwise
$J(H)=G$. Let $B$ be its inverse image. For any $a\in A$ replace
$B$ outside $D$ by $B-a$ outside $D$, keeping $B$ inside $D$.
This still gives a normalized complement modulo $H$. Indeed
all tile points are in $D$, so on each exterior coset this
simply translates the entire tiling. If $x\in K\setminus D$,
both codes contain $x$ because it is a common period. Thus
$x,x+a\in B$ for every $a\in A$. The two representations
$x+a=a+x=0+(x+a)$ force $a\in H$. But now $A_K$ is a singleton,
contradicting $K<P(K)$.

Every subgroup of a sharp series therefore stays in $D$, contrary
to its final group being $G$. This proves generation after
translation. The unique maximal family in the sharp case is
the entire family of codes. The theorem gives the corollary.

## Sharp multipliers

Fix any primes $p,q$ and choose an odd $a>1$ coprime to $pq$
and greater than $p$. In
$\mathbb Z_{aq}\times\mathbb Z_p$ take the product of a centered
interval of length $a$ and the whole second factor. The interval
has only the subgroup of multiples of $a$ as normalized complement,
since the intervals must meet end to end. The full initial period
followed by that subgroup in the quotient gives the exact count
$p^{q-1}$. With initial period zero, injection to
$a\mathbb Z_{aq}\times 0$ and then the whole group, the bound is
one. For $p\ne q$ the ambient group is cyclic. Choosing $a$ prime
above both $p$ and $q$ makes $p,q$ the two smallest prime divisors
in their respective roles. This realizes the indicated lower ratio
for every such pair.
