# A finite metric that defeats one exchange per replacement

[Question and verification](README.md) · [Lean theorem](../../lean/NestedAnswer.lean) · [Small examples](gluing.py)

**Theorem.** For every real factor $A$ and all sufficiently large $k$, there is a fixed finite integer metric on which no online policy with one exchange per atomic replacement guarantees proportional fairness at factor $A$. All sites are feasible. Every population consists of $2k$ distinct voters, so the quota is two. We test the initial panel and each subsequent panel. A policy may use the entire history of populations.

The proof has two steps. We build a target space in which every large subset contains a smaller copy with a unique nearest point at short distances. Then we force each new center into a remote region while reducing the target population. The [separate quantitative argument](REPLACEMENTS.md) bounds the rate of growth of the obstruction.

Fix an integer $R\ge2$. All target distances are natural numbers. Call a subset $Q$ good at depth $j$ when the following hold.

* It has positive even cardinality. From any ambient point whose minimum distance to $Q$ is at most $R$, the minimizing point in $Q$ is unique. This is `UniqueShortMin`.
* At depth zero, $Q$ consists of two points at distance one.
* At positive depth, every $U\subseteq Q$ with $2|U|\ge |Q|$ contains a proper good subset of $Q$ of depth one less.

This is exactly the indicated `CopyTree` predicate. The ambient space for the minimum is important. We will realize a good entire space at each depth. The parameters $q_j,D_j$ bound its size and diameter respectively, with size exactly $q_j$. Begin with $q_0=2$, $D_0=1$. Given $q=q_j$, $D=D_j$ put
$$
L=D+2R+1,\qquad P=4^q,\qquad
\Delta=1+16q^2P,\qquad m=8q\Delta^L,\qquad
q_{j+1}=m,\quad D_{j+1}=L .
$$

## 1. One change to a distance table

Let $d$ be an integer metric bounded by $L$ on a finite set $X$. Let $e$ be the previously constructed metric on an index set $I$ of size $q$ with diameter at most $D$. Choose an injection $a:I\to X$ with $d(a_i,a_j)=L$ for distinct indices. On the same set $X$ put
$$
d'(x,y)=\min\left(d(x,y),\
\min_{i,j\in I}\{d(x,a_i)+e(i,j)+d(a_j,y)\}\right).                 \tag{1}
$$

Only three facts about this minimum are necessary for most of the proof. It is at most the old distance, it is at most each displayed candidate, and if it is strictly smaller than the old distance there are distinct $i,j$ attaining it. Equal indices could not improve the old distance by the triangle inequality. One can implement the definition using a finite image with the old distance inserted, keeping the set nonempty.

Equation (1) is a metric. A zero candidate forces equality of the endpoints. Symmetry uses interchange of $i,j$. For the triangle inequality concatenate minimizing candidates from $x$ to $z$ and from $z$ to $y$. If one or both are old distances, triangle inequalities for $d$ give an eligible candidate. With two changed candidates the intermediate part costs at least
$$
d(a_j,z)+d(z,a_k)\ \ge\ d(a_j,a_k)\ \ge\ e(j,k).
$$
Replace the three consecutive $e$ distances by their shortcut. This leaves one candidate from (1). Also
$$
d'(x,a_j)=\min_i\{d(x,a_i)+e(i,j)\}.                            \tag{2}
$$
Indeed $i=j$ covers the old option and $d(a_k,a_j)\ge e(k,j)$ covers all other exit options. In particular $d'(a_i,a_j)=e(i,j)$.

## 2. Nearest points and nested copies

**Old subsets.** Suppose $Q$ had diameter at most $D$ and satisfied `UniqueShortMin` for $d$. For two tied minimizing points $y,z\in Q$ at changed-metric distance at most $R$ from $x$, take the old distance whenever it has not strictly decreased.

If both are old, they still minimize the old distance since $d'\le d$. If $y$ uses a strict improvement through $a_i,a_j$ and $z$ uses the old distance, then
$$
d(a_i,a_j)\le d(a_i,x)+d(x,z)+d(z,y)+d(y,a_j)\le R+R+D<L .
$$
Here $d(a_i,x)+d(y,a_j)\le R$, and the old distance within $Q$ is at most $D$. This contradicts $i\ne j$. In the remaining case both are strict improvements. The last points $a_j,a_\ell$ of their two shortcuts are at old distance at most $R+D+R<L$ via $y,z$. They coincide. Each of $y,z$ must minimize the old distance from $a_j$ to $Q$, since replacing just the last term of a minimizing candidate cannot improve it. This minimum is at most $R$. Old uniqueness gives equality.

**New subsets.** Let $S\subseteq I$ satisfy uniqueness for $e$ including from every index of $I$. Any minimum in $a(S)$ at distance at most $R$ from $x$ uses (2) with $d(x,a_i)\le R$. There is at most one such $i$ because $2R<L$. A tie therefore gives a tie for the minimum of $e(i,\cdot)$ on $S$ with value at most $R$. Equality follows.

**Induction through the predicate.** Every old good $Q$ of diameter at most $D$ stays good, by induction on its depth. Descendants have the same diameter bound, and a distance one between distinct points must stay one since $d'$ is a metric below $d$ with integer values. No assertion that all old distances persist is necessary. Every good $S\subseteq I$ under the child metric gives a good $a(S)$ under $d'$, also by induction. For the positive-depth step pull the chosen half back to $S$, choose the smaller good subset there and push it forward. Injectivity preserves strict containment and cardinality. At depth zero use (2). In particular $a(I)$ is a new good subset of size $q$, with diameter at most $D$.

## 3. Bounding the choices excluded by distance

On $m$ points start with distance $L$ on distinct pairs. At every vertex $x$ maintain a finite list represented as a set $N(x)$ containing $x$. It starts as $\{x\}$. When performing (1), adjoin the entire chosen set $a(I)$ to $N(x)$ for each chosen $x$. The only distance invariant needed is

$$
0<d(x,y)<L\ \Longrightarrow\
\exists z\in N(x),\quad d(z,y)<d(x,y).                          \tag{3}
$$

Initially this is vacuous. If the distance has not changed, reuse the previous witness. If a strict improvement uses $i,j$ and $x\ne a_i$, then $0<d(x,a_i)<L$. Apply (3) to this old pair and use the same candidate in (1) with its first term decreased. For $x=a_i$ take $z=a_j$, since $e(i,j)>0$.

Provided $|N(x)|\le\Delta$, every ball of integer radius $t<L$ has at most $\Delta^t$ points. Use induction from $t=0$. For $0<t<L$, the ball at $x$ is contained in the union of the radius-$(t-1)$ balls at $N(x)$, by (3) and the inclusion of $x$ itself. In particular each selected point forbids at most $\Delta^L$ other choices when requiring distance $L$. This proof needs no definitions of paths, girth or connectivity.

## 4. Selecting copies greedily

Use at most $2mP$ changes. Count how many times each point has been selected, and select it only if its count is below $16qP$. Each selection adds at most $q$ neighbors, so the list at each point has size at most $1+16q^2P=\Delta$. The total count is at most $2mPq$. Thus at most $m/8$ points have reached the cap.

Use the family of all subsets of $X$ of size at least $m/2$ which still lack a good depth-$j$ subset of size $q$ and diameter at most $D$. It suffices instead to keep a larger family of unhit halves, deleting only those hit by the newly chosen copy. Uncovered sets in either convention cannot return, by §2.

For a nonempty family of $A$ unhit halves, pick $q$ points successively. At each substep retain only those halves containing all points picked so far. Each surviving half contains at least $m/4$ eligible choices. Indeed at most $m/8$ points are excluded by the selection cap and at most $q\Delta^L=m/8$ by proximity to earlier choices. Count incidences of remaining halves and eligible points. Some eligible point occurs in at least a quarter of the remaining halves. Thus the final set occurs in at least $A/4^q=A/P$ halves. All its distances are $L$, so use any bijection with $I$ in (1). To keep the arithmetic integral throughout, maintain $4^r A_r\ge A$ after $r$ choices and conclude $P(A-A')\ge A$ for the next family size $A'$.

Each block of $2P$ changes at least halves the starting count, with empty steps allowed once finished. If the final count $A_*$ satisfies $2A_*>A_0$, then at every step $P(A_t-A_{t+1})\ge A_t\ge A_*$. Summing gives $P(A_0-A_*)\ge2P A_*$, a contradiction. Initially there are fewer than $2^m$ halves since the empty set is excluded. After $m$ blocks there are none left. Every half of the resulting space contains the required proper good subset. The entire ambient space has automatic uniqueness of a nearest point and positive even size $m>q$, so is good at depth $j+1$.

## 5. Spending the exchange for arbitrary budgets

At final depth $R$ write $N=q_R$. For any integer $k\ge N+1$ take $H=k-N/2$ remote regions, **all** with two sides and two points per side. Use every point as a feasible center. Scale target distances by $R$. Within a remote side set the distance between different points to one, and across sides of one region set it to $R$. Across different regions and between any target and any remote use $R(D_R+R)$. This is an integer metric since all within-region and target diameters are at most the common cross distance.

Start with one voter at each target point and at the first point of each remote side. There are $N+2H=2k$ voters. For a factor $1\le A<R$, fairness forces a center in every region, and on every side with both points occupied by voters. In each case the two voters can otherwise compare to the site of the first. Their alternative distances are $0,R$ for a region or $0,1$ for a side. Missing coverage gives strict violations.

At least one side is vacant because $2H>k$. A vacant side is unactivated while fairness holds. Choose a vacant side whose twin is active whenever possible. Otherwise choose any vacant side. Delete the designated target voter and insert on the second point of the chosen side. The only opening must be on that side. No new target center can appear. At most one formerly occupied side can become vacant. A previous vacancy with active twin was filled first. Also, the twin of the chosen side was covered before the move since every region has a center. Thus at most one vacancy with active twin remains. This is exactly the invariant of `RemoteState.Pick.advance` and `Pick.exchange`. The inequality $H>N/2$ ensures a vacant side exists whenever one is needed.

After $t$ deletions of target voters, let $a$ be the number of singly activated regions with both sides served, $b$ the number with a vacant twin and $c$ the number doubly activated. Then $b\le1$, $t=2c+a+b$, and at least $H+c+a$ remote sites are used. Even $t$ implies $a\ge b$, so at most $(N-t)/2$ target sites remain. The prior `target_bound` supplies precisely this step. Restrict to any nonempty proper even subset by deleting its complement in the current target one at a time. At the end of each such block $t$ is even. The target sites can only shrink throughout.

## 6. From histories to a terminal pair

Given a proposed real factor $A$, choose an integer $r\ge\max(1,A)$ and set $R=r+1$ before constructing the metric. Since all distances are nonnegative, a policy that succeeds at $A$ also succeeds at $r$. The pair test used in [NestedGame](../../lean/NestedGame.lean) is then necessary. For distinct $u,v$ compare the pair against $u$. Their alternative distances are zero and $d(u,v)$, so at least one voter must have a center within $r\,d(u,v)$.

Call a pair $(Q,C)$ of remaining target voters and target centers realizable if some legal history yields them with the remote invariant above. For even nonempty $Q$ we have $2|C|\le |Q|$. Every proper even nonempty subset of $Q$ can be reached with a subset of $C$ by continuing the witnessing history. This is the [survival condition](../../lean/ReplacementBound.lean). The use of an existential history here permits the policy to remember every previous population.

In a good copy mark the unique nearest voter for each remaining target center at distance at most $R$ in the unscaled metric. At most half the voters are marked. The unmarked set contains a good copy of the next smaller depth. Restrict to it. For every surviving center whose previous minimum was at most $R$, the new minimum increases by at least one. A greater minimum stays greater than $R$. Starting from depth $R$, this leaves a pair at distance one whose distances to every surviving target center are at least $R$.

After scaling, this pair has mutual distance $R$ and both service distances are at least $R^2$, including from remote centers. This contradicts the pair test since $rR<R^2$. The metric and the threshold $K=N+1$ were chosen independently of the policy. In [NestedAnswer](../../lean/NestedAnswer.lean), `replacement_failure` combines the construction, the history argument and the real-valued proportional test.
