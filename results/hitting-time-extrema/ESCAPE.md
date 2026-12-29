# A bound from directed edge recursions

Let $G$ be a connected simple undirected graph with $n$ vertices, $m=n-1+k$ edges and $k\ge1$. Write $\varphi=\max_{x,y}H(x,y)$ for its largest directed mean hitting time. Put
$$
 M=2m+1,\qquad \eta=\frac{128\log M+32}{M},\qquad
 \gamma=1+2\eta+\sqrt{5+8\eta+4\eta^2},
$$
using the natural logarithm.

**Theorem.** If $m\ge300000$ and $n>\gamma(k-1)$, the minimum of $\varphi$ is $2m+1$, attained exactly by a star with $k$ disjoint edges added among its leaves. Here $\gamma<13/4$ and $\gamma=1+\sqrt5+O((\log m)/m)$.

The substance is the following bound. A graph of minimum degree at least two with $\varphi\le M$ must satisfy $n\le\gamma(k-1)$. Indeed once a leaf exists, the [leaf argument and construction](MINIMUM.md) apply. The hypotheses ensure $n\ge2k+2$ since $\gamma>3$ and $m\ge300000$.

## Short paths

Assume the minimum degree is at least two and $\varphi\le M$. For any target $y$, write $f(z)=M-H(z,y)$, so $0\le f\le M$. The first-step equations give
$$
 d_z(1+f(z))\ge\sum_{w\sim z} f(w),
 \qquad \sum_{w\sim y} f(w)=d_y(M+1)-2m .
 \tag{1}
$$
The inequality is equality except at the target. If $a,y,b$ are consecutive vertices of degree two with outer neighbors $u,v$, then $f(a)+f(b)=M+3$ and $2f(a)=M-2+f(u)$, $2f(b)=M-2+f(v)$. In particular $f(u)+f(v)=10$, even if $u=v$. By (1), $22d_u\ge M-2$ and likewise for $v$. Thus there are vertices of degree at least three, called branch vertices, and every path between successive branch vertices has length $L\le4$. These paths partition the edges. A path returning to the same branch vertex uses two distinct incidences there.

## A recursion on directed edges

Set $q^{(0)}_{ij}=1$ for each oriented edge $i\to j$, and let
$$
 A^{(t)}_{ij}=\sum_{w\sim i,\ w\ne j}q^{(t)}_{wi},\qquad
 q^{(t+1)}_{ij}=\frac{A^{(t)}_{ij}}{1+A^{(t)}_{ij}}.
$$
The iteration decreases coordinatewise. It has a positive lower bound. For an oriented edge with initial vertex of degree two, let $h$ be its distance backwards to the preceding branch vertex along its path. Set $h=0$ for a branch initial vertex. Then $0\le h\le3$ and $q^{(t)}_{ij}\ge1/(5+h)$ by induction. At a branch vertex there are at least two other terms of size at least $1/8$, and at degree two the preceding term has distance $h-1$.

Write $q,A$ without superscript for the limits, and set $r=1-q$, $r^{(t)}=1-q^{(t)}$. The fixed point is approached at the rate
$$
 0\le q^{(t)}_{ij}-q_{ij}\le7(7/8)^t q_{ij}. \tag{2}
$$
The base case follows from $q\ge1/8$. For the induction use
$$
 q^{(t+1)}_{ij}-q_{ij}
   =r_{ij}r^{(t+1)}_{ij}(A^{(t)}_{ij}-A_{ij}),\qquad
 r_{ij}A_{ij}=q_{ij},\qquad r^{(t+1)}_{ij}\le7/8 .
$$

For every fixed target, (1) implies
$$
 f(i)\ \ge\ r^{(t)}_{ij} f(j)-16t q^{(t)}_{ij}. \tag{3}
$$
This holds at $t=0$. Insert the lower bounds at all neighbors other than $j$ in (1). The result is
$$
 (1+A^{(t)}_{ij}) f(i)\ge f(j)-16t A^{(t)}_{ij}-d_i .
$$
Now $16A^{(t)}_{ij}\ge2(d_i-1)\ge d_i$, proving (3) at the next step.

Let $C_y=\sum_{w\sim y}q_{wy}$. Use (3) towards $y$ and $f(y)=M$ in the identity of (1). By (2),
$$
 (M+16t)(1+7(7/8)^t) C_y\ge 2m-d_y .
$$
Thus **for every vertex $y$**, $1/C_y\le1+\eta$. Indeed if $d_y\ge8$ then $C_y\ge1$. Otherwise take $t=\lceil 8\log M\rceil$, so $(7/8)^t\le1/M$ and
$$
 \frac1{C_y}\le \frac{(M+128\log M+16)(1+7/M)}{M-8}
 \le 1+\frac{128\log M+32}{M}.
$$
The last inequality reduces to $1920\log M+368\le M$, valid for $M\ge600001$ by monotonicity. In this range $\eta<1/300$ since $\log(600001)<14$. Substitution gives $\gamma<13/4$.

## An exact count on paths

Consider a path of length $L$ between successive branch vertices, directed from one end to the other. At the first end let $a=1/A_{ij}$ for the outgoing edge into this path, and at the other end let $b$ be defined in the reverse direction. At each degree-two vertex the reciprocal of the forward $q$ increases by one. Consequently on the edge from position $i$ to $i+1$, with $0\le i<L$, the two $q$'s are $1/(1+a+i)$ forward and $1/(L+b-i)$ backward. At every position, including the two ends,
$$
 \frac{1}{C_i}=\frac{(a+i)(b+L-i)}{L+a+b}\le1+\eta . \tag{4}
$$
Here $C_i$ denotes the value at that position. This argument uses incidences, so it also covers coincident ends.

Charge each vertex one unit, split over its neighbors proportionally to the incoming $q$'s. The shares on the edge from $i$ to $i+1$ sum to
$$
 \frac{a+i}{L+a+b}+\frac{b+L-i-1}{L+a+b}
 =1-\frac1{L+a+b}.
$$
Summing over paths gives
$$
 n=\sum_{\rm paths}\frac{L}{L+a+b}(L-1+a+b),
 \qquad k-1=m-n=\sum_{\rm paths}\frac{L}{L+a+b}. \tag{5}
$$

## Bounding each summand

We show $L-1+a+b\le\gamma$. First, at a branch endpoint whose other end contributes $1/(L+b)\le1/2$ to $C$, one has $a<8/5$. Otherwise $C=1/a+1/(L+b)\le9/8$. For each other neighbor $w$, the outgoing $q$ to $w$ is at most $C/(1+C)\le9/17$. At $w$ the sum excluding this term is at least $300/301-9/17$, so the incoming $q$ from $w$ exceeds $5/16$. There are at least two such terms, a contradiction to $1/a\le5/8$. Even with the weaker $1/(L+b)\le1$ we have $a<2$ by the same reasoning, using $C\le3/2$ and $300/301-3/5>1/3$.

Write $s=a+b$.

* **$L=1$.** If either endpoint parameter is below one then $s<3$. Otherwise both are below $8/5$ by the previous paragraph, so $s<16/5$.
* **$L=2$.** Both parameters are below $8/5$. By (4) in the middle, $ab\le1+\eta(2+s)\le1+26\eta/5$. If $z=\max(a,b)\le11/10$ then $s\le11/5$. Otherwise $z+(1+26\eta/5)/z$ increases over $[11/10,8/5]$, so
  $$
   L-1+s\le1+\frac85+\frac58(1+26\eta/5)
          =\frac{129}{40}+\frac{13}4\eta<1+\sqrt5.
  $$
  The last bound follows from $\eta<1/300$ and $(2683/1200)^2<5$.
* **$L=3$.** By (4) at the two internal vertices, $ab+\max(a,b)\le1+\eta(3+s)$. If $z=\max(a,b)$, the left side equals $z(1+s-z)$ and is at least $\min(s,s/2+s^2/4)$ by concavity on $[s/2,s]$. Thus $s\ge2$ is impossible, and
  $$
  s^2+(2-4\eta)s\le4+12\eta .
  $$
  Solving this quadratic gives $2+s\le\gamma$.
* **$L=4$.** Inequality (4) in the middle gives $ab+s\le\eta(4+s)$, so $s\le4\eta/(1-\eta)<1/5$.

The two identities in (5) finish the proof.
