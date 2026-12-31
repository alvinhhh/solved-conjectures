# Neither converse holds in the stability criterion

**Priority correction · 31 December 2026.** AccelerateHumanity’s [25 December counterexamples](https://github.com/AccelerateHumanity/open-math-swarm/blob/4e23852852d96ec96d60c656b807cb4930bfff46/work/p17/2301_04252_Problem_7_18/writeup.md) already settle both parts of Problem 7.18. The first uses injective maps that are not onto. The second uses a product with an idempotent-free semigroup. See also the [earlier Lean proof](https://github.com/AccelerateHumanity/open-math-swarm/blob/4e23852852d96ec96d60c656b807cb4930bfff46/work/p17/2301_04252_Problem_7_18/solution.lean). We withdraw the priority claim and exclude this entry from the original count. The proof below gives examples with the minimum possible number of generators and includes finite presentations.

[Problem 7.18](https://arxiv.org/pdf/2301.04252v3#page=52) of Araújo,
Bentz, Kinyon, Konieczny, Malheiro and Mercier concerns their
[Theorem 2.16](https://arxiv.org/pdf/2301.04252v3#page=10).
For a semigroup $S$ consider the following conditions.

1. $S$ is stable.
2. If $x$ is naturally conjugate to $y$ and $x\le y$ in the Mitsch order,
   then $x=y$.
3. $S$ contains no isomorphic copy of the bicyclic monoid.

The authors prove $1\Rightarrow2\Rightarrow3$, and equivalence under
regularity. **Both reverse implications fail.** Each failure occurs
in an idempotent-free semigroup on two generators, and also in one
with a finite presentation on two generators. Two generators are
necessary. The first counterexample is cancellative.

## Conventions

As in [§2.4](https://arxiv.org/pdf/2301.04252v3#page=9), left stability
means that $x\in S^1xy$ implies $xy\in S^1x$ for all $x,y$. Here $S^1$
supplies an identity if needed. Stability requires this and the dual
right condition. Natural conjugacy uses $g,h\in S^1$ with
$$
 xg=gy,\qquad yh=hx,\qquad hxg=y,\qquad gyh=x.
$$
The order uses $s,t\in S^1$ with $sx=x=sy$ and $xt=x=yt$.
For either relation an identity witness forces equality, so on
unequal pairs it suffices to work in $S$ itself.

## 1. Trivial order without stability

For the bare failure $2\nRightarrow1$, an example already follows
from [East and Higgins, Examples 13(i)](https://arxiv.org/pdf/1906.02313v2#page=4).
Their unstable semigroup of real matrices with rows $(a,0),(b,1)$,
$a,b>0$, lies in a group, so cancellation in $sx=sy$ forces equality
on comparable pairs whenever $s$ is internal. We give a two-generator
example using the classical positive cone of the Klein bottle group
[Deroin, Navas and Rivas, Figure 8](https://arxiv.org/pdf/1408.5805#page=99).

Take
$$
 G_+=\{(n,z)\in\mathbb N\times\mathbb Z:n>0\ \text{or}\ z>0\},
 \qquad (n,z)(m,w)=(n+m,z+(-1)^n w).
$$
This is a subsemigroup of the group given by the same rule on
$\mathbb Z^2$. Indeed a product of degree zero has both degrees
zero and its second coordinate is a sum of positive integers.
The group identity is excluded. Thus cancellation holds, there
are no idempotents, and $ux=x$ is impossible for $u,x\in G_+$.
The Mitsch order is equality. Natural conjugacy is equality too,
since for unequal conjugates the equations give $(gh)x=x$.

Put $t=(0,1)$ and $c=(1,0)$. We have $c=t(ct)$ but
$ct=(1,-1)\notin G_+^1c$. The elements of degree one in this
left ideal have nonnegative second coordinate. This violates
left stability. Likewise $c=(tc)t$ while $tc\notin cG_+^1$.

The generators $t,c$ also give a presentation with just the relation
$tct=c$. To see this, reducing $tctct$ in either order gives
$c^2t=tc^2$. Every nonempty word reduces to one of
$$
 t^r\quad(r>0),\qquad
 t^r c^n\quad(n>0,\ r\ge0),\qquad
 c t^r c^{n-1}\quad(n,r>0).
$$
Indeed, append letters on the right. Appending $c$ preserves this
list. For an appended $t$, move it left across pairs $cc$. In the
second form an even $n$ raises $r$ by one, while an odd $n$ gives
$t^rctc^{n-1}$ and a cancellation if $r>0$. In the third form
an odd $n$ raises $r$ by one, while an even $n$ gives
$ct^rctc^{n-2}$ and one cancellation. Exponent zero here means
omitting a block. The images of the forms are $(0,r)$, $(n,r)$,
$(n,-r)$ respectively. They are distinct and exhaust $G_+$.

More generally the positive cone of a left-ordered group is stable
exactly when the order is bi-invariant. For positive $c,t$, if
$ctc^{-1}<1$, its inverse $u$ is positive and $c=u(ct)$, while
$ct\notin G_+^1c$. If $c^{-1}tc<1$, use $c=(tc)(c^{-1}tc)^{-1}$
to contradict right stability instead. Thus stability makes the cone
invariant under conjugation by each positive element and its inverse.
These conjugations exhaust the nonidentity group elements as conjugators,
so the order is bi-invariant. Conversely, for an invariant cone,
$ct=(ctc^{-1})c$ and $tc=c(c^{-1}tc)$ are already in the required
ideals for all positive $c,t$.

## 2. A comparable conjugate pair without a bicyclic submonoid

The mechanism uses three relations. Suppose $p,q,y$ belong to a
semigroup and
$$
 py=yp,\qquad qy=yq,\qquad pqy=y. \tag{1}
$$
Set $x=qyp$. Then $y(pq)=y$ and
$$
 (qp)y=x=y(qp),\qquad px=yp,\qquad xq=qy.
$$
It follows that $(qp)x=x=x(qp)$, giving $x\le y$ with
$s=t=qp$. Also $pxq=y$ and $qyp=x$, giving natural conjugacy with
$g=q,h=p$. The task is to realize (1) while keeping $x\ne y$ and
excluding all idempotents.

Use nonempty binary words in letters $A,B$. Retain their first and
last letters, their action on $\mathbb N$ by composition from right
to left, and a tag. Let $Q(n)=n+1$ and $P(n)=\max(n-1,0)$.
Letter $A$ acts by $Q^2$ and $B$ by $P$. The tag is

* **high** with value $k$ if the word contains $k>0$ adjacent
  occurrences of $AA$, counting overlaps,
* **low** with value $2\ell-1$ otherwise, where $\ell$ is its length.

These records multiply by concatenation. Indeed, combine tags of the
same level by adding the values, and tags of different levels by
keeping the high tag. Insert one extra tag of value one between
the two records, high precisely when the last letter of the first
record and first letter of the second are both $A$. This counts
the new adjacency and gives $2(\ell_1+\ell_2)-1$ in the all-low
case. Hence the multiplication is well defined and associative.
Take the semigroup consisting of the records attained by words.

A high record squared has at least twice its previous high value.
A low record squared either becomes high or strictly increases its
low value. There are no idempotents, hence no copy of any monoid,
since its identity would give an idempotent.

Now take the records of
$$
 q=BA,\qquad p=B^3 A,\qquad y=B^4 A^2.
$$
Each begins with $B$ and ends with $A$, so their joins never create
a new $AA$. The first two are low and the third is high of value
one. All words in $p,q,y$ using $y$ exactly once therefore have
the same boundary letters and tag. They can be compared just by
their actions. Those of $q,p,y$ are $Q,P,1$ respectively, since
$PQ=1$. This proves (1). But $x=qyp$ acts by $QP$ and sends zero
to one, whereas $y$ fixes zero. Thus the distinct pair violates
condition 2.

For a finitely presented example take the semigroup on $A,B$
with the three relations (1) expanded using the displayed words.
It maps onto the record semigroup. Therefore it too has no
idempotents and the same two words are distinct in it. The
equations proving order and conjugacy hold by (1) alone.

In particular every homomorphism from either second example into a
stable semigroup identifies $x,y$, because it preserves the displayed
witnesses and the target satisfies condition 2. Thus neither example
in this section can be residually finite, as all finite semigroups
are stable.

Finally, every one-generator semigroup is commutative and therefore
stable, since $xy=yx$ already lies in both principal ideals of $x$.
This proves the asserted minimum for both failures.
