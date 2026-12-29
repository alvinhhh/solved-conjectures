# Which semigroups have natural conjugacy equal to Green's D?

[Corollary 2.11](https://arxiv.org/pdf/2301.04252v3#page=8) gives equality
for bands. Here is a test for arbitrary semigroups and a quadratic
multiplication-table test for finite ones. In the latter, the input
beyond Green's classes consists of idempotents and the sizes of two
images per nonregular class.

Write $T=S^1$. Use $\mathcal L,\mathcal R$ for equality of principal
left and right ideals in $T$, and $\mathcal D=\mathcal R\circ\mathcal L$.
Write $L_x,R_x,D_x$ for the corresponding classes. The usual Green
relations commute. For example, $x=ub,\ b=u'x,\ b=yv,\ y=bv'$
give $x\,\mathcal R\,uy\,\mathcal L\,y$ since $xv'=uy$,
$(uy)v=x$ and $u'uy=y$. The opposite argument gives the reverse
inclusion. These formulas also prove transitivity of the composite.

## The general criterion

Choose any generating set $A\subseteq S$ of $T$ as a monoid, possibly
all of $S$. On $S\times S$ put the directed edges
$$
                        (sa,b)\longrightarrow (a,bs)
           \qquad(s\in A,\ a,b\in S).
$$
For each $x$, let $C_x$ be the strongly connected component containing
$(x,x)$. On $L_x\times R_x$ define
$$
               \pi_x(a,b)=ub=av,\qquad a=ux,\quad b=xv,\quad u,v\in T.
$$
Holding either multiplier fixed proves independence of the other.

**Component test.** For one $x$ from each $\mathcal D$-class require
$C_x$ to meet every fibre of $\pi_x$. This is necessary and sufficient
for $N=\mathcal D$. More precisely,
$$
 C_x\subseteq L_x\times R_x,\qquad
 N(x)=\pi_x(C_x),\qquad D_x=\pi_x(L_x\times R_x).                 \tag{G}
$$
The same test on regular classes reduces to requiring every regular
element of $S$ to be idempotent.

**Proof.** For each $t\in T$, let $E_t$ be the relation consisting of
all pairs $((ta,b),(a,bt))$ with $a,b\in S$. Following $E_s$ by
$E_t$ gives exactly $E_{st}$, with intermediate vertex $(ta,bs)$.
Since $E_1$ is the diagonal and $A$ generates $T$, reachability is the
union of the $E_t$ over $T$. Thus
$(a,b)\in C_x$ precisely when
$$
              x=ga,\quad b=xg,\qquad a=hx,\quad x=bh
                           \qquad(g,h\in T).
$$
These give the asserted class memberships. The projection is $hxg$
and $gh$ fixes $x$ on both sides. Conversely any such $g,h$ yield
$(hx,xg)\in C_x$. The [local identity test](PROOF.md) proves the
middle assertion of (G).

For the last assertion take $a=ux$, $x=u'a$, $b=xv$, $x=bv'$.
Then $ub\,\mathcal L\, b\,\mathcal R\, x$ since $u'ub=b$.
Conversely if $x\,\mathcal R\, b\,\mathcal L\, y$, write
$x=bv'$, $y=ub$, $b=u'y$. Then $a=ux$ satisfies $u'a=x$ and
$\pi_x(a,b)=y$. This proves (G). Since $N$ is an equivalence
(witness pairs compose as $(g,h),(p,q)\mapsto(gp,qh)$),
one representative per class suffices. Paths for $C_x$ may be
restricted to $L_x\times R_x$, as every intermediate vertex on a
closed walk through $(x,x)$ belongs to $C_x$.

An element $x=xtx$ is $\mathcal R$-related to the idempotent $xt$.
Idempotence is preserved by $N$ as in
[Proposition 2.9](https://arxiv.org/pdf/2301.04252v3#page=8), proving
necessity on regular classes. Conversely every pair of
$\mathcal D$-related idempotents is naturally conjugate by
[Theorem 2.10](https://arxiv.org/pdf/2301.04252v3#page=8).
Here is a direct verification. Take $e\,\mathcal R\,k\,\mathcal L\,f$
with $e^2=e,\ f^2=f$. Write $e=ku,\ f=vk$. Then $ek=k=kf$,
so $q=fue$ has $kq=e,\ qk=f$ since $kq=kue=e$ and
$qk=fuk=vkuk=vek=vk=f$. Also $qkq=fq=q$. Thus $(k,q)$ gives the witnesses.
Regularity is constant on $\mathcal D$-classes, since a regular
element has an idempotent in each of its $\mathcal L$ and
$\mathcal R$ classes, and either such idempotent implies regularity.
This proves the last claim. $\square$

The component test may use infinite data. Even the multiplication
inside each individual $\mathcal D$-class, together with all Green
partitions, is insufficient. Let $B=\{b_0,b_1\}$ be a right zero band,
$X=\{x_0,x_1\}$, and adjoin zero. In both examples set $x_i x_j=0$
and $x_i b_j=x_j$. Use $b_j x_i=x_i$ in the first and
$b_j x_i=0$ in the second. The two actions commute, and every
product with two $X$ letters vanishes. In both, $B,X,\{0\}$ are
the $\mathcal R$ and $\mathcal D$ classes, with singleton
$\mathcal L$ classes. In the first case $g=b_j,\ h=b_i$ send
$x_i$ to $x_j$ by natural conjugacy. In the second no internal
product can fix $x_i$ on the left.

## Finite class formula

Choose a minimal idempotent $e\in T$ with $ex=x=xe$, under the order
$f\le e$ if $fe=ef=f$. This exists for finite $S$ since $1$ qualifies.
For **every** finite semigroup,
$$
           N(x)=\{qxp:p,q\in T,\ ep=p,\ qe=q,\ pq=e\}.           \tag{F}
$$
One inclusion is the local identity test. For the other, take
$x=ghx=xgh,\ y=hxg$. Put $t=egh e$. Positive powers of $t$ all
support $x$ and are in $eTe$. Some $t^k$ is idempotent by finiteness
(take a multiple of the period past the preperiod), hence $t^k=e$ by
minimality. Use $p=t^{k-1}eg,\ q=he$. These satisfy the three
requirements and $qxp=hxg$. This proof needs only minimality and
the existence of an idempotent power of each $t$ used.

**Finite D test.** Require every regular element to be idempotent.
For a representative $x$ of each remaining class choose $e$ as above.
Write $B=D_e$ in $T$. Require
$$
                         |D_x|=|Bx|\,|xB|.
$$
These conditions characterize $N=\mathcal D$.

To see this, the regular classes are rectangular bands under the first
condition. Indeed, for $p,q$ in such a class use an idempotent
$k\,\mathcal R\,q,\ k\,\mathcal L\,p$. Then $pqk=p$ and $kpq=q$.
Thus $pq$ is in the row of $p$ and column of $q$. Two idempotents
in one $\mathcal H$-class coincide, so $pqp=p$. The class of a
newly adjoined identity is a singleton. In (F), $p\,\mathcal R\,e$
and $q\,\mathcal L\,e$, so $N(x)\subseteq BxB$. Conversely for
$p,q\in B$, use $ep,qe$ in (F), since $epqe=e$. Thus $N(x)=BxB$.
From $qxp$ recover $qx$ and $xp$ by right and left multiplication
by $e$, respectively, since $epe=eqe=e$. Conversely $qx$ and $xp$
determine $qxp$ by associativity. This proves the product formula.

**Finite diagonal test.** Require at most one idempotent per
$\mathcal D$-class and, for each $x$, require every element of
$H_e=L_e\cap R_e$ to commute with $x$, for one minimal supporting
$e$ as above. These conditions characterize $N$ equal to equality.

Indeed all $\mathcal D$-related idempotents are naturally conjugate.
Every $p\in H_e$ has a two-sided inverse $q$ in $eTe$ (compress its
left and right inverses by $e$). Thus $qxp=x$ is necessary, so
$xp=px$. Conversely $(p,q)$ in (F) gives an idempotent $qp$
$\mathcal D$-related to $e$ via $p$. It must equal $e$. This puts
$p,q$ in $H_e$, so $qxp=qpx=x$ as required.

For a multiplication table on $n$ elements both finite tests take
$O(n^2)$ time on a word RAM. Compute $\mathcal L$ and $\mathcal R$
by strongly connected components in the two multiplication graphs,
and $\mathcal D$ by the connected components of their union of
equivalence classes. Regular classes are the ones containing
idempotents. Tabulate $|eT|$ for each idempotent, and for each $x$
scan for a supporting idempotent minimizing this size. If $f<e$,
then $fT\subsetneq eT$, since $e=fu$ would give $fe=e$.
The required image sizes or commutation tests take a further linear
scan per $x$. This counts the cost of reading the table and uses no
enumeration of candidate witness pairs for each $x$.

## Why finiteness matters

Extend the free monoid on four letters by an ideal
$\{x_i:i\in\mathbb Z\}\cup\{0\}$ with all its internal products zero.
Let a letter of weight $(u,v)$ act by $s x_i=x_{i+u}$ and
$x_i s=x_{i+v}$. Use weights $(1,0),(-1,0),(0,1),(0,-1)$.
Translations commute and addition extends both actions to words.
The words have singleton $\mathcal D$-classes by length, while
all the $x_i$ form one $\mathcal H$-class. For $d=j-i$, take
words $g,h$ of weights $(0,d),(0,-d)$ to carry $x_i$ to $x_j$.
Thus $N=\mathcal D$. But the only supporting idempotent for $x_i$
is the empty word and its $\mathcal D$-class is a singleton.
Consequently $D_e x_i D_e=\{x_i\}$ even though the natural class is
infinite.
