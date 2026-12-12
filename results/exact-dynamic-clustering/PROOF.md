# Exact eligibility with a constant number of exchanges

[Question and checks](README.md)

**Theorem.** Let $k\ge1$, let $M$ be a fixed set of at least $k$ feasible sites in a metric space, and assume that every finite nonempty set of agent locations has a minimum enclosing ball with center in $M$. A deterministic online algorithm can maintain exactly $k$ distinct sites under arbitrary single insertions and deletions, with $(1,190)$ proportional fairness and at most **15 exchanges per update**. It runs in polynomial time for an explicit finite metric. The last section gives a version without enclosing-ball minimizers.

Agents have distinct identities and may share locations. For an update from $C$ to $C'$ count $|C'\setminus C|$ exchanges. When the population has size $n>0$, put $h=\lceil n/k\rceil$. For every group $S$ of at least $h$ current agents and every $y\in M$ we require some $i\in S$ with
$$
 d(i,C)\le190\,d(i,y).
$$
We test only nonempty groups, so an empty population imposes no condition. Use fixed tie rules throughout.

Call a committee a **$D$-cover at quota $q$** if every closed ball with center $y\in M$ and radius $R$ containing at least $q$ agents satisfies $d(y,C)\le DR$. With $q=h$, take $R=\max_{i\in S}d(i,y)$ and choose any farthest member. The triangle inequality gives the fairness factor $D+1$, including when $R=0$.

The algorithm runs two short plans in parallel. Each works at a fixed internal quota while carefully omitting a few agents. Transferring between successive plans costs only a constant number of exchanges per step, even though both plans keep changing.

## 1. A fixed quota

Fix $q\ge1$ and assume that the population never exceeds $kq$. We adapt the qualified groups of [Micha, Panda and Varsamis, §4](https://arxiv.org/abs/2612.10239v1). The following primitive gives a 21-cover with one exchange per insertion or deletion.

For a set $G$ of exactly $q$ agents, let $r(G)$ denote its minimum feasible enclosing radius and $c(G)$ a fixed minimizing site. Let $\rho(i)$ be the minimum $r(G)$ over all such sets containing $i$, or infinity if none exist. This minimum uses the entire current population of the primitive. A group $G$ qualifies when
$$
 r(G)\le 2\rho(i) \quad(i\in G).
$$
Maintain a maximal disjoint family of qualifying groups, with a designated feasible site within $8r(G)$ of each $c(G)$. Initialize greedily, using the enclosing sites. A group counts as assigned for as long as it belongs to this family. Its members are assigned and all other agents are free.

When $x$ arrives, dissolve every group that ceases to qualify. When $x$ departs, dissolve its group if it has one. Other groups survive deletion since the remaining local radii can only increase. Refill greedily to maximality. Give **all** newly formed groups the same site $p$, a closest feasible site to $x$. This site is available even after $x$ departs.

To justify the distance bound, let $H$ be a newly formed group and $R=r(H)$.

* If $x$ arrived and belongs to $H$, then $d(c(H),p)\le2R$. Otherwise, on insertion, $H$ meets some dissolved group $G$ at an agent $i$. Indeed, an entirely free old group could not gain qualification on insertion. Put $g=r(G)$. Since $H$ existed as a set before the update, $g\le2\rho_{\rm old}(i)\le2R$. Some $j\in G$ now belongs to a group of radius less than $g/2$. That witness contains $x$, since otherwise $G$ could not have qualified before. Hence $d(i,x)\le 2g+d(j,x)<3g$ and $d(x,p)<g/2$. Adding $d(c(H),i)\le R$ gives the desired $8R$.
* On deletion, if $H$ meets the dissolved group $G$ at $i$, again $g\le2R$. Now $d(i,x)\le2g$ and $d(x,p)\le g$. Thus $d(c(H),p)\le7R$.
* Otherwise, on deletion, all members of $H$ were previously free. By old maximality some $i\in H$ had $\rho_{\rm old}(i)<R/2$. Its old minimizing group contained $x$ since $\rho_{\rm new}(i)\ge R/2$. Thus $d(i,x)<R$ and $d(x,p)<R/2$, which suffices.

There are at most $k$ groups. Keep each distinct designated site once and fill to size $k$ with old sites whenever possible. Only $p$ can be new.

For each finite $\rho(i)$ we claim $d(i,C)\le20\rho(i)$. Induct over the ordered finite list of these radii. If assigned, $i$ is within $9r(G)\le18\rho(i)$ of its designated site. Otherwise choose a minimizing group through $i$. If it contains an assigned $j$, then $d(i,j)\le2\rho(i)$ and $\rho(j)\le\rho(i)$, giving the claim. If all members are free, the group fails qualification by maximality. Some $j$ has $\rho(j)<\rho(i)/2$, and induction gives $d(i,C)\le2\rho(i)+20\rho(j)\le12\rho(i)$. This last case cannot occur at zero. Every agent in a ball containing $q$ agents has $\rho(i)\le R$, proving the 21-cover.

For explicit finite $M$, compute $\rho(i)$ by minimizing over sites the larger of the distance to $i$ and the site's $q$th nearest agent distance. To refill, scan each site and each agent distance $T$ from it for $q$ free agents within $T$ with $\rho(i)\ge T/2$. Any group found qualifies. Any available qualifying group supplies such a trial at its minimum enclosing site and radius.

## 2. A plan for twice the switching interval

For $k\ge12$ set $L=\lceil k/9\rceil$. Then $k\le9L$ and $6L\le k$. The latter holds directly for $L=2$ and follows from $k\ge9L-8$ for $L\ge3$. A plan starting at population $n_0$ uses the fixed quota
$$
 q=\max\{1,\lceil(n_0-2L)/k\rceil\}.
$$
It remains valid for $2L$ updates. We have $n_0\le kq+2L$ and $h\ge q$ throughout at positive populations.

At initialization prepare $p=\max(0,n_0+2L-kq)$ disjoint batches of $q+1$ agents. When $p>0$ there is room because
$$
 p(q+1)-n_0=q(n_0-kq)+2L(q+1)-kq
 \le 2L(2q+1)-kq\le(6L-k)q\le0.
$$
Take a remaining agent $x$ as leader and its $q$ nearest other remaining agents as companions. Remove the batch from the pool and repeat. If $R_x$ is the greatest companion distance from $x$, every later leader $z$ satisfies $d(x,z)\ge R_x$. Keep this order. Any deletion of a batch member permanently spoils that batch, even if the member later returns.

At each time omit the leaders of the first $s=\max(0,n-kq)$ intact batches. After $I$ insertions and $J$ deletions, if $s>0$ then
$$
 s=n_0+I-J-kq\le p-J.
$$
At most $J$ batches have been spoiled, so these leaders exist.

Run §1 on the retained agents, whose number is $\min(n,kq)$. An insertion omits at most one additional leader. On deletion, if $s$ was positive, the selected prefix shrinks by one. If a selected batch was spoiled, its leader drops out of the omitted list. Otherwise the last selected leader drops out. If $s$ was zero, no leader was omitted. Consequently the retained population changes by at most one deletion and one insertion. Process the deletion first to respect capacity. The virtual committee has recourse at most two.

When $s=0$, all agents are retained. When $s>0$, $h\ge q+1$. A ball of radius $R$ at quota $h$ either contains $q$ retained agents or contains at least two omitted leaders $x,z$ in that order. In the latter case $R_x\le d(x,z)\le2R$, and the $q$ companions of $x$ are intact and retained within $3R$ of the ball center. Thus throughout the plan we have a **63-cover at the actual quota**.

## 3. Switching between two moving committees

Suppose $A_t,B_t$ for $0\le t\le L$ are size-$k$ committees, each with recourse at most two, each a $D$-cover for the same demands at the current time. We construct an output starting at $A_0$ and ending at $B_L$, with recourse at most 15 and cover factor $3D$. There is no stability assumption on the demands.

For each $b\in B_0$, fix a nearest parent $f(b)\in A_0$. The inactive set $U$ starts at $B_0$ and only shrinks. At a new step write $A,B$ for the current committees. Remove from $U$ every departed site. Call all sites in $B\setminus U$ active. In particular, entering and reintroduced sites are active.

While $U$ is nonempty, each $a\in A\setminus A_0$ must have a *distinct* reserved active site $b_a$ satisfying
$$
 d(a,b_a)\le d(a,b)\qquad(b\in U).
$$
Initially there are no such sources. Cancel reservations whose source has left $A$ or whose site has left $B$. Keep all other reservations, since shrinking $U$ preserves their inequalities. For each missing reservation take a nearest remaining inactive site to its source, activate it by removing it from $U$, and reserve it. It cannot be reserved already. Stop repairs if $U$ empties. At most two entering sources and two departing targets can require repair. Finally activate nine more inactive sites, or all of them if fewer remain. Thus $U$ empties by step $L$ since $9L\ge k$. No reservations are needed once it empties.

Require the output to contain
$$
 W=(B\setminus U)\cup f(U).
$$
There are at most $k$ distinct requirements regardless of coinciding parents. Initially $W\subseteq A_0$. Add exactly the missing requirements to the previous output and discard equally many old sites outside $W$, possible since $|W|\le k$. The parent set only shrinks. New requirements come from at most two entering sites of $B$, four repairs and nine scheduled activations. Recourse is at most $2+4+9=15$. Once $U$ is empty the output equals $B$.

For a current demand $(y,R)$ choose $a\in A$ and $b\in B$ within $DR$ of $y$. If $b$ is active, we are done. If $b$ is inactive and $a\in A_0$, its parent satisfies $d(b,f(b))\le d(b,a)\le2DR$. If $a\notin A_0$, its reserved active site satisfies $d(a,b_a)\le d(a,b)\le2DR$. Either way some required site is within $3DR$ of $y$.

This is related to the fixed-endpoint interpolation of [Fan, Lemma 6.1](https://arxiv.org/pdf/2611.17296v1#page=39). The reservations handle arrivals to the source committee and losses from the destination committee during the switch.

## 4. The online execution

Start plan $P_j$ on the current population at time $jL$ for $j=0,1,\ldots$. Use $P_0$ directly through time $L$. For $j\ge1$, over the next $L$ steps starting at time $jL$, switch from $P_{j-1}$ to $P_j$. Each plan is used only within its $2L$-step guarantee. The previous output equals the required start exactly, so initialization of a switch is free. The two inputs are always unmixed plans. Therefore the factor never compounds, giving $3\cdot63=189$ for balls and 190 for fairness. No step reads a future update.

If $k<12$, simply recompute §1 at the true quota whenever the population is nonempty, using arbitrary fillers at zero. This costs at most $k\le11$ exchanges. This completes the theorem.

## 5. A variant for general feasible sets

If a possible agent lies outside $M$ at distance zero from $M$, no finite guarantee is possible even with a singleton population. A finite committee has positive distance from this agent, while feasible alternatives approach it arbitrarily closely.

In all other cases fix for each agent location $i$ a feasible proxy $p(i)$ at distance at most twice its infimal distance to $M$. This includes $M=X$, taking $p(i)=i$. We give a **334** fairness factor with the same 15 exchanges. Replace each minimum enclosing radius in §1 by the fixed score
$$
 r(G)=\max\left\{\max_{i\in G}d(i,p(i)),\
           \min_{j\in G}\max_{i\in G}d(i,j)\right\}.
$$
The score bounds each proxy distance and half the diameter. A group inside a feasible ball of radius $R$ scores at most $2R$. Define qualification and $\rho$ with these scores. Maintain the direct invariant that every member of a group is within nine times its score of the designated site. Initially use the proxy of a minimizing $j$ in the second term, costing at most twice the score.

On either update designate $p(x)$ for new groups. Let $S$ be the new group's score. Insertion into this group costs at most $3S$ per member. In the other insertion case from §1, the dissolved group scores $g\le2S$ and the smaller witness through $x$ has score below $g/2$. Thus $d(i,x)\le3g$ and $d(x,p(x))\le g/2$, giving a total at most $2S+3g+g/2\le9S$. Deletion meeting the dissolved group costs at most $2S+3g\le8S$. Deletion freeing a formerly unqualified group costs at most $2S+S+S/2$ by its old smaller witness. The argument uses only scores of fixed sets, so old qualification and maximality have exactly the same implications as in §1.

The induction yields $d(i,C)\le20\rho(i)$ again. Choose $q$ agents in any eligible ball of radius $R$. If one is assigned its distance to service is at most $18\cdot2R$. Otherwise some member has $\rho(i)<R$ by maximality, and its distance to service is at most $20R$. This gives a 37-cover in §1, hence fairness factor $37\cdot3\cdot3+1=334$.

For a polynomial implementation given proxy and distance queries, scan pivots $j$ and thresholds $T$ drawn from pair and proxy distances. Include $j$ and select $q-1$ others within $T$ of it, all including $j$ with proxy distance at most $T$. For local minima require the specified member. For qualification use free agents with $\rho\ge T/2$. A target group's minimizing pivot and score supply a successful trial. Each accepted group has score at most the trial threshold.
