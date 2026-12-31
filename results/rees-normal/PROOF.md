# When a zero sandwich entry forces the whole semigroup

This chapter treats primary conjugacy and the relations it determines. The other chapters cover [natural, zero-avoiding and linear conjugacy](COMPONENTS.md), [prescribed labels](PATHS.md), [inactive rows and columns](INACTIVE.md) and [the order criterion](ORDERS.md).

Let $S=M^0(G;I,\Lambda;P)$ with $G$ any group, $I,\Lambda$ nonempty.
There is a zero and there are triples $(i,a,\lambda)$. The product
with $(j,b,\mu)$ is zero if $p_{\lambda j}=0$ and otherwise is
$(i,a p_{\lambda j} b,\mu)$. The matrix entry $p_{\lambda i}$
determines the **support** of the cell $(i,\lambda)$. A cell is
supported when this entry is nonzero. A **hole** is a zero entry.
It is internal if its row and its column both contain a nonzero entry.

The following answers concern **closed unions** of ambient classes.
For regular matrices, meaning that every row and column meets the
support, see [Mesyan, §6 and Theorem 19](https://arxiv.org/pdf/2503.02148#page=12)
for primary steps and primary chains. The argument below allows
inactive rows and columns too. For natural conjugacy see
[Araújo et al., Theorem 2.19](https://arxiv.org/pdf/2301.04252v3#page=11)
where one must allow equality
separately for unsupported nonzero elements, since the identity can
be adjoined. We use the notation of
[Problem 7.19](https://arxiv.org/pdf/2301.04252v3#page=52).

## Primary conjugacy over any group

Write $D$ for zero together with all the unsupported cells. These
are exactly the nilpotents. They all square to zero. The support is
**Ferrers** if its row neighborhoods are linearly ordered by inclusion,
equivalently if two rows and two columns never induce just two
opposite nonzero entries. This is also called the
[chain graph condition](https://www.graphclasses.org/classes/gc_442.html).

**Theorem.** If the matrix has an internal hole, the only nonempty
primary-normal subsemigroup is $S$, with exactly one possible
exception. In the Ferrers case $D$ is the unique proper one.

This includes every completely zero-simple Rees matrix semigroup
whose sandwich matrix has a hole. Closure under a single reversal
(primary step) and under arbitrarily many reversals (primary chain)
are the same condition, although a single step need not be transitive.
Mesyan's [Corollary 21](https://arxiv.org/pdf/2503.02148#page=15)
gives universality for the congruence he denotes by $\sim_s$ in the
regular case with a hole. That congruence permits multiplication by
arbitrary ambient elements. A subsemigroup need only multiply its
own members.

**Proof.** A nonzero entry $p_{\mu j}=u$ allows a cut
$$
 (i,a,\lambda)=(i,a,\mu)(j,u^{-1},\lambda).
$$
Its reversal is zero at a hole. When $p_{\lambda i}=s\ne0$ the
reversal is $(j,u^{-1}s a,\mu)$. Thus including zero forces all
of $D$, and including a supported element meets every supported
cell. These are the elementary transfers behind Mesyan's theorem.
More explicitly, two supported triples $(i,a,\lambda),(j,b,\mu)$
with conjugate labels $sa,ub$ are related by one reversal. Pick
$r$ with $r s a=b u r$ (since $ub$ and $bu$ are conjugate) and
use factors $(i,a r^{-1}u^{-1},\mu),(j,r,\lambda)$.

Let $T$ be a nonempty primary-normal subsemigroup. Fix an internal
hole $p_{\lambda i}=0$ with $p_{\lambda j}=u\ne0$ and
$p_{\mu i}=v\ne0$. If $T$ meets $D$ it contains zero by squaring.
Otherwise it meets the two supported cells $(j,\lambda),(i,\mu)$.
Taking a product in this order supplies zero again. Thus $D\subseteq T$.

If a supported cell occurs, **every cell is occupied**. The transfers
occupy supported cells and $D$ fills the unsupported cells. For arbitrary
$k,\rho$, choose $(k,c,\mu)$ and $(j,d,\rho)$ from $T$. Then
$$
 (k,c,\mu)(i,b,\lambda)(j,d,\rho)=(k,cvbud,\rho).
$$
The middle label $b$ varies freely in $G$, so the cell $(k,\rho)$
is full. This forces $T=S$.

Finally $D$ is closed under reversal because both $xy$ and $yx$
are supported precisely when both connecting entries are nonzero.
Two unsupported factors give a supported product precisely at a
forbidden two-by-two pattern. This proves the theorem. $\square$

[Houghton and Sullivan, p.163](https://doi.org/10.1017/S0017089500005577)
already characterize products of nilpotents by alternating paths.
The Ferrers test for closure follows from paths with two factors.
The argument above uses the extra supported element and ambient
conjugacy. It does not assume that the nilpotents alone generate $S$.

In the Ferrers case there is also a sharp size parameter. Let $r$
be the number of distinct **proper** row neighborhoods, counting
the empty one if present. For finite $r$ the least positive $k$
with $D^k=\{0\}$ is $r+1$. A nonzero product of $m$ unsupported
triples requires the successive neighborhoods to decrease strictly.
The next column belongs to the preceding neighborhood and lies
outside the next. The first neighborhood must be proper as well.
Conversely list the proper neighborhoods in decreasing order,
choose the first column outside the first set and each later
column in the preceding difference. These choices give a nonzero
product of length $r$ when $r>0$. The case $r=0$ has $D=\{0\}$.
Infinitely many distinct neighborhoods give arbitrarily long
nonzero products by the same construction with finite subchains.

## The other matrices

If the whole matrix is zero, any subset containing zero works.
Otherwise, in the absence of an internal hole, the support is a
nonempty rectangle on the active rows and columns. Choose either
all or none of $D$. On supported cells keep exactly
$$
              p_{\lambda i}a\in A
$$
for a single subset $A$ of $G$. Allow $A$ empty but discard the
empty final union. The exact tests on $A$ are

1. $xy\in A\Rightarrow yx\in A$ for $x,y\in G$.
2. For every rectangle of supported entries
   $s=p_{\lambda i},u=p_{\lambda j},t=p_{\mu i},v=p_{\mu j}$,
   including repetitions, require
   $sa,vb\in A\Rightarrow t a u b\in A$.

The cut above transports the label $p_{\lambda i}a$ unchanged to any
supported cell. At a single such cell this label identifies its
subgroup with $G$, forcing test 1. Test 2 expresses product closure
and in particular makes $A$ multiplicatively closed. Conversely,
a product of supported cells stays supported and a factor in $D$
forces the product into $D$. Reversing a product either keeps both
products in $D$ or exchanges the two factors $ta$ and $ub$ in
the group label. This proves sufficiency. The two parameters are
recovered from membership of zero and from any supported cell.

For a torsion group a nonempty $A$ is a normal subgroup. Normalize a
row and a column of the support rectangle to consist of identities
by changing coordinates as below. The tests then say exactly that
$A$ contains every nonzero normalized entry. Necessity uses the
rectangle with the identity row and column meeting opposite the
entry under test, placing that entry at $u$ and taking $a=b=1$.
Sufficiency follows by group multiplication. The coordinate
change of [List II](COMPONENTS.md) conjugates $p_{\lambda i}a$
by $B_\lambda^{-1}$ and therefore preserves the test set. For a
completely simple semigroup use a full matrix and omit zero.
Take a nonempty $A$ satisfying tests 1 and 2 for arbitrary groups,
or equivalently the stated normal subgroup when $G$ is torsion.

## Other conjugacies

[The natural and zero-avoiding lists](COMPONENTS.md) use the
connected components of the support, and in general have more
parameters. Otto conjugacy is universal because of zero.

When the matrix has a nonzero entry, shift normality gives exactly
the primary list, even for infinite $G$. Primary steps imply shift.
Conversely, a supported element has
nonzero powers in its cell indefinitely. In any shift $xg=gy$,
$yh=hx$, $gh=x^k$, $hg=y^k$ of positive lag, if $x$ is supported
then $xg$ is nonzero since $xgh=x^{k+1}\ne0$. Also $y$ cannot be
nilpotent, since $(gh)^m=g(hg)^{m-1}h$ for $m\ge2$. Unless a
multiplier is the adjoined identity, comparing coordinates in
$xg=gy$ shows that the two group labels are conjugate. The same
then follows for the reversed direction. This is exactly the
primary class test on supported cells. All of $D$ already lies
in one primary chain when there is a nonzero matrix entry. If
the matrix is identically zero and the semigroup has more than one
element, every pair is shift conjugate at lag two using zero
multipliers, whereas primary conjugacy is equality. In this last
case **only** the whole semigroup is shift normal.

Every semigroup here is an epigroup, since a supported element belongs
to its cell group and every other element squares to zero. Thus trace
and shift conjugacy agree throughout by
[Corollary 3.3](https://arxiv.org/pdf/2301.04252v3#page=16).
