# Exact eligibility with a constant number of exchanges

[Question and checks](README.md)

**Theorem.** Fix an integer $k\ge1$, a set of possible agents and a set $M$ of feasible sites in the same metric space. Agents have distinct identities and may share locations. There is a deterministic online policy that maintains exactly $k$ distinct sites, with $(1,190)$ proportional fairness and at most **15 exchanges per update**, if and only if both of the following hold.

1. $M$ contains at least $k$ sites.
2. If an agent has feasible sites arbitrarily close to its location, some feasible site is at distance zero from it.

The policy must work from every finite starting population under arbitrary single insertions and deletions. For explicit finite metrics the construction below is polynomial. Condition 2 is automatic for finite $M$, for $M$ equal to the whole metric space, or whenever the enclosing minima in [Micha, Panda and Varsamis, §2](https://arxiv.org/pdf/2612.10239v1#page=4) exist. The proof also works if distances are symmetric, nonnegative and obey the triangle inequality without separating identities.

Count $|C'\setminus C|$ exchanges from $C$ to $C'$. For every nonempty group $S$ of at least $h=\lceil n/k\rceil$ current agents and every $y\in M$ we require some $i\in S$ with
$$
 d(i,C)\le190\,d(i,y).
$$
An empty population imposes no fairness condition. Repeated populations leave the committee unchanged.

**Necessity.** The size condition is immediate. If condition 2 fails for $x$, start with $x$ alone. Every finite nonempty committee has minimum distance $\delta>0$ from $x$. For any proposed positive factor $b$ choose $y\in M$ at distance less than $\delta/b$ from $x$. The singleton meets quota one and violates the guarantee. This argument applies even to a static solution.

**Sufficiency.** Assume both conditions. Fix all choices in advance. Call a committee a **$D$-cover at quota $q$** if every closed ball with center $y\in M$ and radius $R$ containing at least $q$ agents satisfies $d(y,C)\le DR$. For $q=h$ and $n>0$, take $R=\max_{i\in S}d(i,y)$ and choose any farthest member. The triangle inequality gives fairness factor $D+1$, including at $R=0$.

We run two short plans in parallel. Each works at a fixed internal quota while omitting a few agents. Transferring between successive plans costs only a constant number of exchanges per step, even though both plans keep changing.

## 1. A fixed quota

Fix $q\ge1$ and assume the population never exceeds $kq$. We adapt the qualified groups of [Micha, Panda and Varsamis, §4](https://arxiv.org/abs/2612.10239v1). This step gives a 21-cover with one exchange per insertion or deletion.

For each nonempty finite set $G$ of agents, choose a feasible enclosing ball with center $c(G)$ and radius $r(G)$ at most $5/4$ times the infimal feasible enclosing radius. Make the same choice for the same set at all times. If the infimum is positive, the definition of infimum suffices. If it is zero, all pairwise distances in $G$ vanish by the triangle inequality. Condition 2 supplies a site at distance zero from any one member, hence from them all.

Let $\rho(i)$ be the minimum $r(G)$ over sets of exactly $q$ current agents containing $i$, or infinity if there are none. This minimum uses the entire current population of the primitive. A size-$q$ group $G$ qualifies when
$$
 r(G)\le \tfrac32\rho(i) \quad(i\in G).
$$
Maintain a maximal disjoint family of qualifying groups, with a designated feasible site within $8r(G)$ of each $c(G)$. Initialize greedily, using the enclosing sites. Call agents in these groups assigned and all remaining agents free.

When $x$ arrives, dissolve every group that ceases to qualify. When $x$ departs, dissolve its group if it has one. Other groups survive deletion since the remaining local radii can only increase. Refill greedily to maximality. Give **all newly formed groups** the same site $p=c(\{x\})$. This site is available even after $x$ departs. Whenever a group of radius $t$ contains $x$, its center is feasible, so $d(x,p)\le5t/4$.

Let $H$ be a newly formed group and $R=r(H)$.

* If $x$ arrived and belongs to $H$, then $d(c(H),p)\le R+5R/4$.
* Otherwise, on insertion $H$ already qualified in the old population, since insertion can only reduce local minima. By old maximality it meets a dissolved group $G$ at some $i$. Write $g=r(G)$. Old qualification gives $g\le3R/2$. Some $j\in G$ now belongs to a group of radius $t<2g/3$ witnessing the loss of qualification. That witness contains $x$, since otherwise $G$ could not have qualified before. Following the path from $c(H)$ through $i,j,x$ gives
$$
 d(c(H),p)\le R+2g+2t+5t/4\le29R/4.
$$
* On deletion, if $H$ meets the dissolved group $G$ at $i$, again $g\le3R/2$ by old qualification. Both $i$ and $x$ were in $G$, so $d(c(H),p)\le R+2g+5g/4\le47R/8$.
* Otherwise, on deletion all members of $H$ were previously free. By old maximality, $H$ did not qualify. Some $i\in H$ had an old witness of radius $t<2R/3$. It contained $x$ because $H$ now qualifies. Thus $d(c(H),p)\le R+2t+5t/4\le19R/6$.

Each bound is at most $8R$. The strict witness cases cannot arise when $R=0$. There are at most $k$ groups. Keep each distinct designated site once and fill to size $k$ with old sites whenever possible. Only $p$ can be new.

For every finite $\rho(i)$ we claim $d(i,C)\le16\rho(i)$. Induct over the ordered finite list of these radii. An assigned agent has a designated site within $9r(G)\le27\rho(i)/2$. Otherwise choose a minimizing group through $i$. If it contains an assigned $j$, then $d(i,j)\le2\rho(i)$ and $\rho(j)\le\rho(i)$, giving a bound of $31\rho(i)/2$. If all members are free, the group fails qualification by maximality. Some $j$ has $\rho(j)<2\rho(i)/3$. Induction gives $d(i,C)\le2\rho(i)+16\rho(j)\le38\rho(i)/3$. Again this last case cannot occur at zero. Every agent in a ball containing $q$ agents has $\rho(i)\le5R/4$ by taking a size-$q$ subset through it. Thus the center of the ball is within $R+16(5R/4)=21R$ of the committee.

For explicit finite $M$, always take exact minimizing centers. Compute $\rho(i)$ by minimizing over sites the larger of the distance to $i$ and the site's $q$th nearest agent distance, using infinity if there are too few agents. Indeed that value is the smallest radius at that site for $q$ agents including $i$. For a refill, scan each site and each agent distance $T$ from it for $q$ free agents within $T$ with $3\rho(i)\ge2T$. They qualify because their true minimum radius is at most $T$. Recompute and store their actual minimizing center and radius. Conversely every available qualifying group supplies such a trial at its own minimizing center and radius. Repeat until no group can be added. There are at most $k$ additions in a refill.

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

## 5. Scope and formal statement

The finite algorithm uses the scans in §1, selection of nearest agents in §2 and the finite reservation and filling steps of §3. Each requires only polynomially many distance evaluations, comparisons and elementary operations per update. With explicit rational distances these operations have polynomial bit cost. For an infinite feasible set the result is an existence theorem. An implementation needs access to the fixed enclosing choices, distances and $k$ distinct sites for filling. No polynomial bound for such an oracle is assumed.

The [Lean criterion](../../lean/OnlineFairness.lean) fixes an initial function of the population and a transition function of the old population, the old committee and the current population. These functions are chosen **before** the universal quantifier over streams. A finite history extends by idling. The result applies equally to histories produced adaptively from past outputs.

To represent repeated locations, take a disjoint union of agent identities and feasible sites, pull distances back along the location map and allow only the site copies as centers. Any extra test at a site copy already satisfies the zero-distance condition. The formal statement allows any finite population of these identities. Restricting to the agent copies gives the specified streams. Conversely, a failure of the zero-distance condition for an agent already prevents success on its singleton stream.

The formal proof maintains a set of positions from which a legal reply always exists. A position has witnesses for its hidden groups, batches and switch state. The proof may select these witnesses anew at each step. In particular it permits nested choices of omitted leaders and allows the first two plans to start simultaneously. The outgoing plan has age at most $L+t$ after $t$ steps of the switch, which guarantees the same $2L$ horizon at startup and during later switches. The implementation in §§1–4 keeps its auxiliary data across steps. Both constructions give the same bounds. The Lean theorem uses classical choice and asserts existence of the online policy. Runtime and the particular tie choices of the finite implementation are justified in the written argument.
