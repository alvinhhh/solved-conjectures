# Shift equivalence in the centralizer of an idempotent

Work in ZFC and write maps on the right. Let $e$ be an idempotent on a nonempty set $X$, let $R=Xe$, and put
$$
 k_r=|\{x:xe=r,\ x\ne r\}|,\qquad
 R_q=\{r\in R:k_r\ge q\}
$$
for cardinals $q$, including zero. Write $\theta$ for the least cardinal with $R_\theta$ finite and $N=|R_\theta|$. This exists since $R_{|X|^+}$ is empty. In particular, $N$ is finite even when the capacities are unbounded, and if $R$ is finite then $\theta=0$ and $N=|R|$.

**Theorem.** In $C(e)$ shift equivalence is exactly the transitive closure of primary conjugacy. In fact, suppose $a,b,g,h\in C(e)$ satisfy
$$
 ag=gb,\quad bh=ha,\quad gh=a^m,\quad hg=b^m,\qquad m\ge1.
$$
Put $D=N+m-1$. There is a ladder of $m+2D$ primary steps from $a$ to $b$ in $C(e)$ with forward and backward composites $g b^D,h a^D$. This suffices for existence and makes no claim of optimal length. A lag-zero pair, if allowed, gives a lag-one pair by appending $b$ to $g$.

A carrier in the proof is a nonempty set with an idempotent, viewed as fibres over roots. All maps between carriers respect their idempotents. On an arrow $u$ forward and $v$ backward the two dynamics must be $uv$ and $vu$. Either arrow then intertwines those dynamics. A ladder of length $l$ gives a lag-$l$ pair by composing its arrows in both directions, since each round trip across one edge contributes one power of the dynamics. This proves the easy implication.

A carrier *fits* if its roots inject into $R$ with each nonroot fibre size bounded by the capacity of its assigned root. It then admits an inclusion $i$ into $X$ and a retraction $p$ with $ip=1$, both respecting idempotents. Send unused points in an assigned fibre to its root, and unused fibres to any one root of the carrier. Thus a ladder with endpoints on $X$ and all carriers fitting can be transferred to $X$. Replace each arrow $f$ from stage $j$ to stage $k$ by $p_j f i_k$, using identities at the endpoints. At an internal stage both round trips become $p_j a_j i_j$, and the endpoint composites are unchanged.

## 1. Making large fibres periodic

Use $a$ first. The restriction of $a$ to its periodic roots is a bijection. For $t\ge0$ let $P_t(r)$ be $r$ if $ra^t$ is nonperiodic, and otherwise the unique periodic root $p$ with $pa^t=ra^t$. In particular $P_0$ is the identity. Set
$$
 T_t(a)=\{(P_t(xe),xa^t):x\in X\},\qquad
 F_t(x)=(P_t(xe),xa^t).
$$
Give this carrier the idempotent $F_t(x)\mapsto F_t(xe)$ and dynamics $F_t(x)\mapsto F_t(xa)$. Indeed the root tagged by $s=P_t(xe)$ is $(s,sa^t)$, since $sa^t=(xe)a^t$.

Across edge $t$ from $T_{t-1}$ to $T_t$ use
$$
 F_{t-1}(x)\longmapsto F_t(x),\qquad
 F_t(x)\longmapsto F_{t-1}(xa).
$$
These are well-defined because $P_t(P_{t-1}(r))=P_t(r)$ and $P_{t-1}(ra)=P_t(r)a$. The latter identity follows by testing whether $ra^t$ is periodic. The arrows respect the idempotents and their two round trips give the stated dynamics, also proving well-definedness of the dynamics. Identify $T_0$ with $X$. Through stage $t$ the forward composite is $F_t$, and the backward composite takes the second coordinate.

Every $T_t$ fits. Assign a periodic tag $s$ to $sa^t$ and a nonperiodic tag $s$ to itself. The assignments are injective and disjoint. A periodic tag costs at most $k_{sa^t}$ by the second coordinate. A nonperiodic tag comes only from $xe=s$, and its cost is at most
$$
                         \min_{0\le i\le t} k_{sa^i},
$$
since the second coordinate factors through $xa^i$, and a root at any such stage can only produce the distinguished point in this fibre. At $t=N$ the $N+1$ roots $s,sa,\ldots,sa^N$ of any nonperiodic tag are distinct, since $sa^N$ is nonperiodic. One has capacity below $\theta$. Thus **every fibre of $T_N$ of capacity at least $\theta$ has a periodic root** under its new dynamics. Periodic tags indeed move by $s\mapsto sa$.

Apply the same construction to $b$. It preserves the lag $m$. For any intertwiner $f$ from $a$ to $b$, use
$$
                     F_N^a(x)\longmapsto F_N^b(xf).
$$
To check well-definedness, the second coordinate becomes $xa^Nf$. Equal source tags either come from the same source root or give equal periodic $N$th images of the roots. In the latter case their images under $f$ are again equal and periodic, giving equal target tags. The induced maps respect idempotents and compose by the displayed rule, and $a,b$ induce the new dynamics. Hence $g,h$ induce a lag-$m$ pair.

## 2. The central ladder

For this section write $A,B$ for the two reduced carriers, $a,b$ for their dynamics, $g,h$ for the induced pair. Write $\bar x$ for the root of $x$ and $k^A_s,k^B_t$ for capacities. Each carrier fits. Every root of capacity at least $\theta$ is periodic in its own carrier.

Let $d=m-1$. Start with $d$ edges on the $A$ side using
$$
 E_l(A)=\{(\bar x,xa^l):x\in A\},\qquad 0\le l\le d .
$$
The tag $s$ has root $(s,sa^l)$ and costs at most $k^A_s$. The forward arrow acts by $a$ on the second coordinate alone and the backward arrow by $a$ on the first alone. Both round trips give the diagonal dynamics. Identify $E_0(A)$ with $A$. Use the analogous ladder on $B$ in reverse at the far end.

Between $E_d(A)$ and $E_d(B)$ put $m$ edges. Stage $0\le j\le m$ consists of the union of the following two sets of tagged pairs:
$$
\begin{aligned}
 &\big((\bar x a^j,\bar x g),\ (xa^{d+j},xg b^d)\big) &&(x\in A),\\
 &\big((\bar y h,\bar y b^{m-j}),\ (yh a^d,yb^{d+m-j})\big) &&(y\in B).
\end{aligned}
$$
A tag $(s,t)$ has root with point pair $(sa^d,tb^d)$. The forward arrow acts by $a$ on the first entry of both pairs, the backward arrow by $b$ on the second entry of both pairs. Forward preserves the first form and uses $yb$ for the second form at the next stage. Backward preserves the second form and uses $xa$ for the first form at the previous stage. The arrows respect roots and yield diagonal round trips.

At $j=0$ the second form occurs in the first by taking $x=yh$. The tag is $(\bar x,\bar xg)$ and the point pair is $(xa^d,(xa^d)g)$, so dropping both second entries identifies this stage with $E_d(A)$. At $j=m$ use $y=xg$ and drop the first entries to obtain $E_d(B)$. These identifications preserve roots and dynamics. The composite from $A$ to $B$ is $g b^d$ since the middle forward arrows keep the second point entry, and the reverse composite is $h a^d$.

At any strictly internal stage $1\le j\le m-1$, the cost $c_{s,t}$ of a tag satisfies
$$
                 c_{s,t}\le \min(k^A_s,k^B_t).
$$
Indeed all point pairs at that tag have the form
$$
                    (z a^d,z g b^{d-j}),\qquad \bar z=s,
$$
using $z=xa^j$ or $z=yh$. They also have the form
$$
                    (w h a^{d-(m-j)},w b^d),\qquad \bar w=t,
$$
using $w=xg$ or $w=yb^{m-j}$. Both exponents are nonnegative. In either representation a root produces the distinguished pair, since $sg=tb^j$ and $th=sa^{m-j}$. This proves both bounds. If $m=1$ there are no such stages.

## 3. Assigning the tags

Fix an internal stage. Tags of cost at least $\theta$ have both entries periodic. For fixed $s$ there is at most one such $t$, since $tb^j=sg$ and $b$ is bijective on periodic roots. Therefore these tags can use the assignments of their $s$ in the fitting of $A$. This consumes at most $N$ roots.

For any $q<\theta$, $\kappa_q=|R_q|$ is infinite. Since both $A$ and $B$ fit, the number of tags of cost at least $q$ is at most $\kappa_q^2=\kappa_q$, by the two bounds above. Group the remaining tags by the cardinal $\kappa_{c_{s,t}}$ and process the groups in increasing order of that cardinal. There are only finitely many distinct such cardinals because $q\mapsto\kappa_q$ is nonincreasing on a well-ordered set, and cardinals have no infinite strictly descending sequence. For a group of value $\kappa$, its least occurring cost shows the group has size at most $\kappa$. Well-order that group in its initial cardinal order. At every assignment fewer than $\kappa$ roots have been used, counting the finite initial assignments, all earlier groups, and the current initial segment. Each tag has $\kappa$ eligible roots, so one is available. This also works for singular $\kappa$ and includes zero-cost tags.

Thus all middle carriers fit. Concatenate the first $N$ edges on $X$ for $a$, the central ladder of $m+2d$ edges, and the first $N$ edges for $b$ reversed. The forward composite takes $x$ to $F_N^a(x)$, then to $F_N^b(xg b^d)$ in the original notation, then to $xg b^{d+N}$. The reverse composite is $h a^{d+N}$. Transferring the whole ladder to $X$ proves the theorem.
