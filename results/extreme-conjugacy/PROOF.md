# Extreme values of natural and shift conjugacy

[Araújo, Bentz, Kinyon, Konieczny, Malheiro and Mercier, Problem 7.17](https://arxiv.org/pdf/2301.04252v3#page=52)
asks for completions of four results. We use their numbering and write $T=S^1$
for a semigroup $S$ with an identity adjoined if needed. Semigroups here
are nonempty. The first two characterizations apply without finiteness,
stability or regularity. [Green classes](GREEN.md) treats the comparison
in Corollary 2.11. [The shift graph](DIRECT.md) gives a criterion for arbitrary
semigroups, including those without idempotents. [Positive covers](COVER.md)
provides a second description in that case and treats an earlier question
on primary conjugacy. [The table algorithm](TABLE.md) computes all finite
natural classes.

## Two tests for natural conjugacy

Write $x\,N\,y$ if there are $g,h\in T$ with
$$
 xg=gy,\qquad yh=hx,\qquad hxg=y,\qquad gyh=x.
$$
If either witness is the identity, the endpoints agree. Equivalently,
allow equality and otherwise take both witnesses in $S$. The four
equations imply $ghx=x=xgh$ and $hgy=y=yhg$. Conversely,
$$
                         ghx=x=xgh,\qquad y=hxg                 \tag{1}
$$
suffice, by direct multiplication. This is the local identity criterion
of [Proposition 2.2](https://arxiv.org/pdf/2301.04252v3#page=6).

**Theorem 1 (Proposition 2.12).** $N$ is universal precisely on
rectangular bands.

**Proof.** Suppose $N$ is universal. First observe that $z\in z^2 S$
is constant on natural classes. Indeed, if $x=x^2s$ and the equations
hold, then
$$
                       y=hx^2sg=y^2hsg.
$$
Likewise $x^2=x$ implies $y^2=y(hxg)=hx^2g=y$, as in Proposition 2.9.

Here is the step that supplies an idempotent. If $b^2=b$ we are done.
Otherwise (1) applied to $b,b^2$ gives $a\in S$ with $ab=ba=b$.
If $a=b$ this again gives an idempotent. Take internal witnesses $g,h$
for $a\,N\,b$ and put
$$
                      u=ag=gb,\qquad v=ha=bh.
$$
We have $uh=gv=a$ and $ua=u,\ av=v$. Thus
$u=u^2h$ and $v=gv^2$. Since $u\,N\,v$, the first observation gives
$v=v^2s$ for some $s\in S$. Consequently
$$
                    a=gv=gv^2s=vs,\qquad a^2=avs=vs=a.
$$
All elements are now idempotent. This removes the extra hypothesis of
[Proposition 2.12](https://arxiv.org/pdf/2301.04252v3#page=8).

For completeness take $c=aba$ in this band. Then $ac=ca=c$.
If $a\ne c$, take internal witnesses with $a=gch$. Idempotence of
$g,h$ gives $ga=a=ah$, so $a=g(aca)h=aca=c$, a contradiction.
Hence $aba=a$. Conversely, in a rectangular band the witnesses
$g=xy,h=yx$ work for $x,y$. $\square$

**Theorem 2 (Proposition 2.13).** $N$ is equality precisely when $S$
satisfies the following single implication, in the language of
multiplication:
$$
        (atb)x=x=x(atb)\quad\Longrightarrow\quad xt=tx
           \qquad(x,a,t,b\in S).                               \tag{2}
$$

In other words, each $x$ commutes with every two-sided factor of every
two-sided local identity for $x$ in $S$. This says that the centralizer
of $x$ contains the upward closure of its local identities in the
$\mathcal J$-preorder. Allowing either outside factor to be the
adjoined identity gives the same test. If $e=atb$ fixes $x$ on both
sides, $e^3=(ea)t(be)$ does too and the outside factors now lie in $S$.

**Proof.** Assume $N$ is equality. Apply (1) at the two cuts of $atb$.
Then $x=tbxa=bxat$, giving $xt=tbxat=tx$.

Conversely suppose (2) holds and take internal witnesses for $x\,N\,y$.
Both $x$ and $y$ commute with both $g$ and $h$, by factoring $(gh)^2$
at $x$ and $(hg)^2$ at $y$. Hence $ygh=gyh=x$ and $xhg=hxg=y$.
The two products $gh,hg$ need not be equal. Instead use
$$
                 x=ygh=ghy=gh(yhg)=(ygh)hg=xhg=y.
$$
This proves the test. $\square$

The conditions in [Proposition 2.13](https://arxiv.org/pdf/2301.04252v3#page=9)
on regular classes alone do not suffice. Any nonabelian group satisfies
both of them and fails (2). At the other end, the implication is automatic
on a free semigroup, even on several generators, since there are no
local identities. Adjoining a new identity to this example preserves
the implication.

## Shift conjugacy in the presence of an idempotent

A **shift of lag $m$**, $m\ge1$, between $x,y$ is a pair $g,h\in T$
satisfying [equation (1.9)](https://arxiv.org/pdf/2301.04252v3#page=4):
$$
               xg=gy,\quad yh=hx,\quad gh=x^m,\quad hg=y^m.
$$
Write $x\,W\,y$ if some such lag exists. A shift at lag one is
primary conjugacy. The intertwining equations then follow from
$x=gh,\ y=hg$.

**Theorem 3 (Proposition 3.7, idempotent case).** If $S$ has an
idempotent, $W$ is universal if and only if $S$ has a rectangular band
ideal $I$ which every element enters by taking some positive power.
In this case $I$ is exactly the set of idempotents. Equivalently, $S$
is an ideal extension of a rectangular band by a nil semigroup, allowing
the one-element quotient. This includes every finite semigroup with
universal $W$.

**Proof.** Assume universality. If $x$ has a shift of lag $m$ to an
idempotent $e$, then
$$
             x^{m+1}=geh=x^{m+2}.
$$
So each element has two equal consecutive positive powers.

We show that comparable idempotents are equal, giving the argument
since in general $\mathcal D$-related idempotents can be comparable.
Suppose $fe=ef=f$ and use a shift from $e$ to $f$. Then $gh=e,hg=f$.
The elements $p=egf$ and $q=fhe$ lie in the monoid $eSe$ and satisfy
$pq=e,\ qp=f$. From $p^n=p^{n+1}$ right multiplication by $q^n$
gives $e=p$. Hence $q=e$ and $f=e$.

For any $s\in S$ the stationary power of $ese$ is an idempotent below
$e$, hence equals $e$. One more multiplication gives $ese=e$. Thus
$es$ and $se$ are idempotents. This proves that the idempotents form
the required ideal and that it is rectangular.

Conversely choose a common $m$ with $e=x^m,\ f=y^m$ in $I$.
Since $ex=xe$ and $ex\in I$, we have $ex=exe=e(ex)e=e$, and likewise
$fy=yf=f$. Put $g=ef,\ h=fe$. They give a shift of lag $m$. Every
idempotent lies in $I$ since all its positive powers coincide. $\square$

In particular universality requires more than the two conditions in
[Proposition 3.7](https://arxiv.org/pdf/2301.04252v3#page=16).
A free semigroup with zero adjoined has a single regular class and no
nontrivial subgroups, but no power of a generator enters that class.
For semigroups without idempotents, the [cover theorem](COVER.md)
gives a description by quotients, with examples at every bounded lag
and with no uniform bound.
