# Computing all natural classes in quadratic time

Let $T=S^1$ and suppose the multiplication table of $S$ has order
$n$. There is a list of at most $2|T|$ partial maps on $T$ whose
undirected connected components are exactly the natural classes.
More strongly, any related pair can be joined by three prescribed
kinds of moves. This works for all elements, including nonregular ones.

An arrow $e\to f$ is a pair $p,q$ with
$$
           ep=p,\quad qe=q,\quad pq=e,\quad qp=f.
$$
The endpoints are idempotents and $pf=p,\ fq=q$. The reverse is
$(q,p)$, and the composite with $(a,b):f\to d$ is $(pa,bq)$.
This is the groupoid of isomorphisms between the idempotents in the
Karoubi envelope, with products written in traversal order. The action
on $x$ supported at $e$ (that is, $ex=xe=x$) sends it to $qxp$,
supported at $f$. This is always a natural conjugacy by the
[local identity test](PROOF.md). Actions compose by associativity.

Partition the idempotents into classes under existence of an arrow.
Choose one centre per class. Use only the following maps.

1. For every idempotent $e$, fix one arrow from $e$ to its centre.
2. For every idempotent, include all arrows from it to itself.
   The proof below shows that the loops at the centres alone suffice.

There are at most $|T|$ maps of the second kind. In fact a loop is
determined by $p$ alone. If $(p,q)$ is a loop at $e$ and $(p,b)$ a
loop at $f$, then $ef=qpf=qp=e$ and $ef=epb=pb=f$. In $eTe$ the
inverse of $p$ is unique.

**Three moves.** Take $x\,N\,y$. By [(F)](GREEN.md) there is an
arrow $C:e\to f$ taking $x$ to $y$, where $e$ supports $x$ and $f$
supports $y$. If $A,B$ are the chosen arrows from $e,f$, their targets
coincide. Traverse $A$, the loop $A^{-1}CB$, then $B^{-1}$. The
composite acts exactly as $C$ does. Conversely each step and its
reverse preserve natural conjugacy. This proves both the three-step
description and the assertion about connected components.

**Algorithm.** In one scan of the ordered pairs $p,q$ compute
$e=pq,\ f=qp$ and check $ep=p,\ qe=q$. Keep one valid pair for each
ordered pair of endpoints, and retain the loops separately. The set of
targets of each idempotent is its entire class, so the first target
in a fixed order can serve as centre. Scan the table elements once
for each selected map to add the edges. Connected components take
linear time in the graph size. The total is $O(n^2)$ time and space
on a word RAM, including the input. An adjoined identity forms a
singleton natural class and can be discarded. The checker tests the three-step description independently
of the connected-component computation.

## Finite version of the shift graph

For comparison the checker also builds the [shift graph](DIRECT.md)
without enumerating conjugators. Let $e$ be the unique idempotent among
the positive powers of $x$. Left multiplication by $x$ permutes $eT$
since a power acts as the identity there. The level-zero image is $eT$
via $u\mapsto eu$ and level $i$ uses the inverse of the permutation
$i$ times on $eu$. This realizes the direct limit. Indeed every class
has a level-zero representative in $eT$ by passing to a sufficiently
high level divisible by the period, and two distinct elements of $eT$
cannot become equal under iteration.

A label-preserving map $eT\to fT$ is determined by the image $v$ of
$e$. Conversely $v\in fT$ with $ve=v$ defines the map $w\mapsto vw$.
It remains to check bijectivity and compatibility with the permutation
(which is equivalent to compatibility with its inverse). The quadratic
time bound above is for natural conjugacy. No runtime claim for this
separate verification of the shift graph is needed.
