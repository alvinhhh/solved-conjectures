# Exact primary length for prescribed composites

Write $e^2=e$ on a nonempty set $X$, $R=Xe$, $X_r=\{x:xe=r\}$ and $k_r=|X_r\setminus\{r\}|$. All maps act on the right. Every arrow on $X$ is required to commute with $e$. A ladder of $m\ge1$ primary steps between $a=a_0$ and $b=a_m$ consists of arrows $u_i,v_i$ with $u_i v_i=a_{i-1}$ and $v_i u_i=a_i$ for $1\le i\le m$. Its composites $g=u_1\cdots u_m$ and $h=v_m\cdots v_1$ satisfy the lag equations
$$
                ag=gb,\qquad bh=ha,\qquad gh=a^m,\qquad hg=b^m.        \tag{1}
$$
Indeed $a_{i-1}u_i=u_i a_i$ and $a_i v_i=v_i a_{i-1}$, so the innermost round trip in either composite product contributes a power that can be moved to the endpoint. The same argument applies to any subladder.

The [ordinary transformation test](https://github.com/alvinhhh/solved-conjectures/blob/main/results/transformation-lags/LAG.md) counts the pairs seen from both ends at each intermediate stage. In a centralizer one must keep track of the root through which each pair travels.

## The criterion

Fix $g,h$ satisfying (1). Look for a ladder of length $m$ on **$R$ alone** realizing $g|_R,h|_R$ between $a|_R,b|_R$. Denote its forward arrows by $U_i$ and its backward arrows by $V_i$. Put
$$
 L_i=U_1\cdots U_i,\qquad P_i=V_m\cdots V_{i+1},
 \qquad H_i=V_i\cdots V_1,\qquad J_i=U_{i+1}\cdots U_m,
$$
with empty products the identity. For each root $r$ at stage $i$ form
$$
\begin{aligned}
 F_{i,r}={}&\{(rH_i,rJ_i)\}\\
 &{}\cup\{(xa^i,xg):x\in X,\ (xe)L_i=r\}\\
 &{}\cup\{(yh,yb^{m-i}):y\in X,\ (ye)P_i=r\}.
\end{aligned}                                                        \tag{2}
$$
**Theorem.** The prescribed composites are realizable in $m$ steps on $X$ if and only if some such root ladder satisfies
$$
                      |F_{i,r}\setminus\{(rH_i,rJ_i)\}|\le k_r        \tag{3}
$$
at every internal stage and every root. In particular one need not search over the intermediate transitions of nonroots.

**Necessity.** Restrict a realizing ladder to the roots. From a point at stage $i$, follow the arrows back to stage zero and forward to stage $m$, recording the pair of endpoints. The root $r$ gives the distinguished pair. The points reached from either endpoint give the other two sets in (2), by the subladder round trips. Every nondistinguished pair must come from at least one nonroot in the indicated fibre, proving (3).

**Sufficiency.** At stage $i$ use the set of triples $(r,p,q)$ with $(p,q)\in F_{i,r}$, projecting each to $(r,rH_i,rJ_i)$. In every such triple $pe=rH_i$ and $qe=rJ_i$, by (1) on roots or the corresponding subladder identities. Between stages $i-1,i$ use
$$
             (r,p,q)\mapsto(rU_i,pa,q),\qquad
             (s,p,q)\mapsto(sV_i,p,qb)
$$
in the two directions. On the distinguished points these are the specified root arrows by the root round trips and intertwining. The forward rule retains a left input $x$ and replaces a right input $y$ by $yb$. For the latter, $P_{i-1}U_i=P_i V_i U_i=b|_R\,P_i$ and $yha=ybh$. The backward rule retains a right input $y$ and replaces a left input $x$ by $xa$, using $L_i V_i=a|_R\,L_{i-1}$ and $xgb=xag$. Thus the rules are defined and respect projections. Each round trip applies the stage dynamics on roots and $(a,b)$ coordinatewise to the point pair, in agreement from either side.

At stage zero the triples are exactly $(xe,x,xg)$, and at stage $m$ they are $(ye,yh,y)$, by (1). The endpoint composites are $g,h$. By (3), embed each intermediate set into $X$ over its roots. Send each unused point back to its own root for a retraction. Replace each arrow by retraction, arrow, inclusion in that order, using the identity identifications at the ends. Inclusion followed by retraction is the identity on the smaller set, so both round trips at each stage still agree. This proves the criterion.

## Roots fixed at both ends

Assume $a|_R=b|_R=1$ and that every $X_r$ has the same size. It is important here that **no restriction** on the intermediate root dynamics is imposed.

There is a ladder of length $m$ precisely when there is a permutation $\sigma$ of $R$ such that for every $r$, the pointed maps $a|_{X_r}$ and $b|_{X_{r\sigma}}$ can be joined by $m$ primary steps on pointed sets of this common size. There is a parallel assertion with lag $m$ replacing length $m$.

Indeed on roots (1) gives two inverse permutations. This proves the lag assertion by restricting to fibres, and conversely by taking disjoint unions. For a ladder follow $r_i=rL_i$. Its forward arrow sends $r_{i-1}$ to $r_i$, and its backward arrow sends $r_i$ back to $r_{i-1}$ since $L_i V_i=a|_R\,L_{i-1}=L_{i-1}$. Thus the full ladder restricts along these fibres. Conversely take disjoint copies of the given pointed ladders, using the source indexing at all internal stages and the permutation to index the last stage. Pointed arrows on the fibres respect $e$ and the two products give the required dynamics.

Consequently on any nonempty number of equal finite fibres the least positive length for such endpoints of least positive lag $m$ is between $m$ and $m+\lfloor m/2\rfloor$. On equal infinite fibres it is $m$. Use the [pointed finite upper bound](https://github.com/alvinhhh/solved-conjectures/blob/main/results/transformation-lags/SHARP.md) or [infinite interpolation](https://github.com/alvinhhh/solved-conjectures/blob/main/results/transformation-lags/LAG.md) on each pair of matched fibres. Extend shorter ladders by trivial steps with the identity. For every $m$ and all sufficiently large common finite sizes, **every** integer in the interval occurs, even with infinitely many roots. Repeat the same pair of pointed maps from [the finite spectrum](https://github.com/alvinhhh/solved-conjectures/blob/main/results/transformation-lags/SPECTRUM.md) on every fibre. Relabelling the fibres cannot shorten either minimum, by the two assertions just proved.

## A different case with no size obstruction

Suppose $R$ is infinite and all nonroot capacities equal the same infinite cardinal $\lambda$. Now allow arbitrary endpoint root actions. Every prescribed pair (1) works without increasing the lag. Use [ordinary interpolation](https://github.com/alvinhhh/solved-conjectures/blob/main/results/transformation-lags/LAG.md) on the infinite set $R$ to realize its restrictions in $m$ steps. Every pair in (2) is in $X_{rH_i}\times X_{rJ_i}$, of size $\lambda^2=\lambda$. Thus (3) always holds.
