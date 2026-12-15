# Prescribing the number of infinity-delta components

[Question and sources](README.md) · [Lean conclusion](../../../lean/TripleAnswer.lean) · [Exact checks](verify.py)

For $S=\langle3,b,z\rangle$, let $L(x)$ be the set of distinct values of
$\max(i,u,v)$ over $3i+bu+zv=x$ with $i,u,v$ nonnegative integers.
Let $\Delta(x)$ contain the positive differences between consecutive members of $L(x)$ and put $\Delta=\bigcup_x\Delta(x)$. Components are maximal runs of consecutive integers in $\Delta$.

**Theorem.** Every positive component count occurs with both multiplicity and embedding dimension three. For $p\ge3$ put
$$b=p^2+1,\qquad z=2b-3p.$$
Then $\Delta$ has exactly $p-1$ components, given by
$$
[1,p+1]\quad\text{and}\quad
[2+(p+1)j,\ p+1+pj]\qquad (1\le j\le p-2).
$$
All intervals here are integer intervals. For example, $p=5$ gives $\langle3,26,37\rangle$ with components $[1,6],[8,11],[14,16],[20,21]$.

## A general occurrence test for large gaps

In this section allow any
$$p\ge3,\qquad b>3p,\qquad 3\nmid b,\qquad z=2b-3p.$$
These assumptions give $3<b<z<2b$. Neither $z$ nor $z-b$ is divisible by three. Thus the triple is minimal. Taking zero, one or two copies of $b$ covers every residue modulo three, so every integer at least $2b$ is represented. In the displayed family $p^2+1$ is always nonzero modulo three.

For any $d>\max(p,b-p^2)$, the following are equivalent.

1. $d\in\Delta(x)$.
2. For some $t\ge0$, $r\in\{0,1\}$ and $1\le h<p$,
   $$
   r+2h\ge3,\qquad x=3t+br+zh,\qquad d=b-ph-\max(0,h-t).
   $$

Consequently, above this cutoff, the spectrum is exactly the union of $[b-ph-h,b-ph]$ for $1\le h<p$, restricted to that range. Indeed one may take $r=1$ and vary $t$ from $0$ to $h$. Precisely the right endpoints in this range occur at infinitely many elements. For an endpoint take $t\ge h$ arbitrarily large. Every other value in this range requires $t<h$, leaving finitely many triples.

### Ordering the factorizations

Index a factorization by $k=u+2v$. Since $3i+bk=x+3pv$, all indices of a given fiber are congruent modulo three. A factorization with $u\le1$ will be called canonical. Write it as $(t,r,h)$ with index $k_0=r+2h$.

If $k<k_0$ then $k+3\le k_0$ and hence $i\ge t+b-ph$. For a later or equal index write $k=k_0+3j$. We have
$$
i+bj+ph=t+pv,\qquad v\le h+2j.
$$
In particular $i+(p+1)j\le t$, and eliminating $v$ gives $pu\le pr+2t$. Thus $u\le\max(t,r)$ since $p>2$ and $r\le1$. If $h<p$, then $v\le h$ at $j=0$, and for $j\ge1$,
$$v\le h+2j\le (p+1)j\le t.$$
Every length at or after this index is therefore at most $\max(t,r,h)$ when $h<p$.

### The first low block

Suppose $L,L+d$ are consecutive. Call factorizations of length at most $L$ low and the others high. A low factorization with $u\ge2$ stays low under
$$(i,u,v)\longmapsto(i+p,u-2,v+1),$$
since the weight and index are unchanged and its length grows by at most $p<d$. Thus the least index admitting a low factorization admits a canonical low one $(t,r,h)$. We must have $k_0\ge3$. Otherwise $h\le1$, no earlier index is possible, and the preceding bound makes every factorization low.

Set $s=\min(h,p,\lfloor b/p\rfloor)$. An explicit factorization of index $k_0-3$ is
$$
(t+b-ps,\ r+2s-3,\ h-s).
$$
All coordinates are nonnegative since $r+2h\ge3$, $p\ge3$ and $b>3p$. This point must be high. Its last two entries are at most $L+p$ because $s\le h\le L$ and $s\le p$. Hence $t+b-ps\ge L+d$ and $d+ps\le b$. The choice $s=p$ would give $d\le b-p^2$. The choice $s=\lfloor b/p\rfloor$ would give $d<p$. Both are excluded. Therefore $s=h<p$.

By the later-index bound the largest low length is exactly $\max(t,h)$, using $h\ge1$. The earlier-index bound and the displayed point with $s=h$ give the smallest high length exactly $t+b-ph$. Their difference proves necessity.

Conversely, start with the parameters in condition 2. The canonical point attains $\max(t,h)$, and the later-index bound excludes larger lengths there. Earlier indices give at least $t+b-ph=\max(t,h)+d$. This value is attained by the point with $s=h$ since $ph\le b$ and $r+2h-3\le h+p<\max(t,h)+d$. This proves the occurrence test.

## Completing the family

Take $b=p^2+1$, so the cutoff is $p$. For $1\le d\le p$ consider $x=3d+bp$. The two factorizations $(d,p,0)$ and $(d+p,p-2,1)$ have lengths $p$ and $p+d$. At index $p$ the first coordinate equals $d+pv$, and at earlier indices it is at least $d+b$. For $p\ge5$ a later index $p+3j$ with $j\ge1$ is impossible. It would give
$$2bj\le2d+2pv\le 2p+p^2+3pj,$$
whereas $2b>p^2+5p$. For $p=3,4$ the same two lengths are consecutive by checking $0\le u,v\le4$ in $3i=x-bu-zv$, which covers all possibilities. Thus $[1,p]\subseteq\Delta$.

In the large-gap formula substitute $h=p-1-j$. At $j=0$ only $p+1$ remains above the cutoff. The other intervals are exactly those in the theorem. Each is nonempty and the next left endpoint exceeds the preceding right endpoint by at least two. This proves the exact count for $p\ge3$.

For one component take $\langle3,4,5\rangle$. In every fiber the substitutions $2\cdot4=3+5$, $2\cdot5=2\cdot3+4$ and $4+5=3\cdot3$, applied from left to right, decrease $u+v$ and change length by at most three. They end at the unique representation with $u+v\le1$, determined by the residue modulo three. Hence no gap can exceed three. The elements $8,9,18$ witness gaps $1,2,3$ respectively, giving one interval.
