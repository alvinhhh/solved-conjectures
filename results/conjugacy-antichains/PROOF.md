# Power tests realize a universal order of semigroup conjugacies

**Priority correction · 31 December 2026.** The existence question had already been answered. [Haobo Ma and Wenlin Zhang’s construction](https://github.com/the-omega-institute/trureturing/issues/29430#issuecomment-6936627991), described publicly on 17 November, uses the size of the semigroup to choose between natural and Otto conjugacy. [A second construction](https://github.com/QingCaiA/semigroup-conjugacy-thresholds/blob/f0393e2e289014ef85221912cd5393eeec25668c/Conjugacy/Antichain.lean#L88-L96), dated 12 December, counts left zeros. We withdraw any claim to the first solution or first formalization of Problem 7.16 and the antichain part of Problem 6.21. This entry is excluded from the original count. The argument below uses power equations and gives a divisibility criterion for inclusion.

A notion of conjugacy here is a uniform equivalence relation on semigroups
that agrees with conjugacy on groups. Order such notions by inclusion on
every semigroup, written $\preceq$. We answer [Problem 7.16 of Araújo
et al.](https://arxiv.org/pdf/2301.04252v3#page=52) and the antichain
part of [Problem 6.21 of Araújo, Kinyon, Konieczny and Malheiro](https://arxiv.org/pdf/1503.00915v2#page=34).
The chain construction in [Jack, §7](https://arxiv.org/pdf/2411.16284)
uses inverse semigroups. The formulas below use only multiplication,
equality, conjunction, disjunction and existential quantification.

## 1. Two cases

Write $O(x,y)$ for the existence of $g,h$ with
$$
 xg=gy,\qquad yh=hx,
$$
and $I(x,y)$ for the existence of $g,h$ satisfying these two equations
and also $hxg=y,\ gyh=x$. Witnesses are in the given semigroup $S$.
In the terminology of [equation (1.3)](https://arxiv.org/pdf/2301.04252v3#page=3)
and [equation (1.8)](https://arxiv.org/pdf/2301.04252v3#page=4),
$O$ is Otto conjugacy and $N(x,y):=(x=y)\lor I(x,y)$ is natural
conjugacy. Indeed a witness equal to a newly adjoined identity forces
$x=y$. For an equal pair the Otto condition already has witnesses $x,x$.

For any finite set $A$ of positive integers let
$$
 S_A(x,y) \quad\Longleftrightarrow\quad
 (x=y)\ \lor\
 \left(O(x,y)\land\bigwedge_{a\in A} I(x^a,y^a)\right).
$$
The notation $S_A$ names a relation. In each conjunct one chooses a fresh
pair of witnesses. The exponent notation abbreviates repeated products,
so this is a union of two primitive positive cases. A primitive positive
case is an existentially quantified conjunction of word equations.

Both $O$ and $I$ are symmetric and transitive. Swap the two witnesses
for symmetry. For transitivity use $(gk,lh)$ when $(g,h)$ carries $x$
to $y$ and $(k,l)$ carries $y$ to $z$. For example,
$(lh)x(gk)=l(hxg)k=lyk=z$. The same witnesses work after replacing
both arguments by their $d$th powers for any $d>0$, since
$x^dg=gy^d$ and $hx^dg=(hxg)y^{d-1}$ for $d\ge 2$.

It follows that $S_A$ is an equivalence relation preserved by all
homomorphisms and by simultaneous positive powers. It contains $N$ and
is contained in $O$. On groups the witnesses $g,g^{-1}$ for a conjugation
show that both endpoints coincide with group conjugacy. Also
$S_{\{1\}}=N$ and $S_{\varnothing}=O$.

A second family allows equality independently at each exponent.
Put
$$
 R_A(x,y)=O(x,y)\land\bigwedge_{a\in A}N(x^a,y^a).
$$
It has the same preservation properties and is an equivalence by
intersection of pullbacks. Always $S_A\subseteq R_A$. On monoids
$S_A=R_A$, since $I(u,u)$ holds with the two identity witnesses.

## 2. Exact implication

**Theorem.** Each of $S_A\preceq S_B$ and $R_A\preceq R_B$ is equivalent to
$$
    \forall b\in B\quad\exists a\in A\quad a\mid b. \tag{1}
$$
It is enough to test inclusion on the nonzero part of finite metabelian
groups with one absorbing zero adjoined.

Sufficiency follows by the power observation above. For necessity suppose
$b\in B$ is divisible by no member of $A$. Give each $a\in A$ one site of
modulus $a$ and add a site $*$ of modulus $b+1$. Denote the moduli by $m_i$.
The abelian group
$$
 V=\prod_i (\mathbb Z/m_i\mathbb Z)^2
$$
admits the action of the elementary abelian group $H$ of even sets of
sites by interchanging the two slots at each chosen site. In
$G=V\rtimes H$ choose translations $x,y$ with $x$ given by $(1,0)$
everywhere and $y$ differing by a flip only at $*$. This group is finite
metabelian since its commutator subgroup lies in $V$.

For translations $v,w$, an intertwiner $(z,s)$ solves
$v+z=z+sw$, hence exists exactly when $v=sw$ for some allowed flip set.
To pass between $x^d$ and $y^d$ one must therefore make the prescribed
odd flip, with freedom to change the choice at any site where $m_i\mid d$.
An admissible even set exists exactly when at least one such site exists.
In particular every $a\in A$ passes and $b$ fails. This works for empty
$A$ as well, when the flip group is trivial.

Adjoin a zero. Otto conjugacy is universal there. For nonzero arguments
neither witness in $I$ can be zero, so $N$ on these arguments is group
conjugacy. Thus the pair passes $S_A$ and fails even $R_B$, proving (1).
All separating monoids are finite inverse monoids.

In particular $S_{\{p\}}$ for distinct primes $p$ are incomparable.
For this special case one can simply take a cyclic group of order $p$ with
zero, and compare a generator with the identity. Their $p$th powers agree
while their $q$th powers for another prime $q$ differ.

## 3. Every strict interval contains every countable order

The order of finite sets under divisibility domination is classically
universal. See [Fiala, Hubička and Long, Theorem 2.1](https://arxiv.org/pdf/1402.3736#page=3).
The convention in (1) reverses their comparison, and we identify sets
that generate the same union of multiples. For completeness we give
a construction that also puts every image in the open interval between any two
comparable distinct members of our family.

Write $L_A(d)$ if $d$ is a multiple of some $a\in A$. Then (1) is
$L_B\Rightarrow L_A$ on positive integers. Unions of finite sets give
disjunction. Pairwise least common multiples give conjunction.
In particular the two constant predicates are represented by
$\varnothing$ and $\{1\}$.

Enumerate a countable partial order, with comparisons $i\le_P j$.
Choose distinct primes $p_j$, omitting any prescribed finite initial
segment. At stage $j$ represent the following predicate by a finite
set $T_j$ using the two operations just described.
$$
 L_{T_j}(d)=
 \bigvee_{\substack{i<j\\ j\le_P i}} L_{T_i}(d)
 \quad\lor\quad
 \left((p_j\mid d)\land
 \bigwedge_{\substack{i<j\\ i\le_P j}} L_{T_i}(d)\right).
$$
Here $i<j$ refers to enumeration order. Inductively $i\le_P j$ implies
$L_{T_j}\Rightarrow L_{T_i}$. When $i$ is added later, the required
implication is a disjunct. When $j$ is added later it follows either
from the displayed conjunction or by transitivity through an earlier
element in its disjunction.

Conversely fix $t$ and a finite prefix containing $t$. Evaluate at
$d$ equal to the product of the primes indexed by $i\le_P t$ within
this prefix. Induction gives $L_{T_i}(d)$ exactly when $i\le_P t$.
Transitivity deals with the first disjunct and with every required
factor of the second one. Thus $T_i$ is nonempty, and these tests
reflect every comparison.

For $S_A\prec S_B$, choose $a\in A$ divisible by no $b\in B$.
Use primes larger than every element of $B$, and put
$$
 C_i=B\ \cup\ \{ak:k\in T_i\}.
$$
Then $S_A\preceq S_{C_i}\preceq S_B$. On inputs $ad$ with $d$ a
product of the new primes, no $b\in B$ divides $ad$ by coprimality.
Thus $L_{C_i}(ad)=L_{T_i}(d)$, which reflects the desired comparisons.
Preservation follows from (1) by scaling. Taking $d=1$ separates the
lower endpoint since no $L_{T_i}(1)$ holds. Taking the prefix product
for $t=i$ separates the upper endpoint. The same proof works for the
$R_A$ family. The argument allows any countable preorder, with equivalent
elements mapped to equivalent formulas.

The same countable monoid detects every inclusion **within** the
$S$ family and every inclusion **within** the $R$ family. It need
not detect comparisons between the families, since $S_A=R_A$ on all
monoids. Take the restricted direct sum of one finite group for
each failure of (1), then adjoin one global zero. Conjugators of a pair
supported in one factor project to that factor, and witnesses in that
factor lift by identities elsewhere.

## 4. Why the two cases are necessary

For every nonempty $A$, no single primitive positive formula defines
$S_A$, even just on finite semigroups with zero. Such formulas are
preserved by direct products, since witnesses can be paired coordinatewise.
Let $x\ne y$ be conjugate in a finite nonabelian group with zero adjoined.
Let $c$ generate the finite semigroup of positive powers with first
zero power $\min A+1$. Both $(x,y)$ and $(c,c)$ satisfy $S_A$.
The product pair is unequal, and at exponent $\min A$ the nonzero
power of $c$ admits no internal witnesses, since multiplying on either
side strictly increases the degree or gives zero. Projection therefore
rules out the second case. Each $S_{C_i}$ constructed in a strict
interval in §3 therefore needs exactly two cases, since $T_i$ and
hence $C_i$ are nonempty.
