# Unbounded loss with three or five centers

[Question, sources and verification](README.md) · [Formal construction](FORMAL.md) · [Finite tests](verify.py)

## 1. What changes on an insertion?

Choose $k$ distinct centers from a fixed feasible subset $M$ of a metric space. For the current $n$ voters set $h=\lceil n/k\rceil$. At factor $A\ge1$, a site $y\in M$ **blocks** the set $C$ if at least $h$ voters $v$ have

$$
d(v,C)>A\,d(v,y).
$$

Absence of such a block is $A$-proportional fairness, or $A$-PF. We use [Definition 2.1 and the incremental model](https://arxiv.org/pdf/2612.10239v1#page=5). An insertion brings one voter. The old centers are evaluated on the updated population.

The [rules in §3](https://arxiv.org/pdf/2612.10239v1#page=7) take a proposed site and reduce a temporary pool of $k+1$ sites back to $k$.

* **LSC.** Assign each voter to any nearest site in the pool. Discard any site with fewer than $h$ assignments.
* **GCCC.** Grow balls at the pool sites simultaneously, still using $k$ in the quota. When an unopened site reaches $h$ remaining voters, open it and remove its captured voters. In the growing version open sites keep taking voters as they reach them. In the truncated version they stop growing. Keep every opened site and complete from the pool if necessary. See [Algorithm 8](https://arxiv.org/pdf/2612.10239v1#page=31).

The paper specifies the removal rules more precisely than the trigger. Here are two separate results. All ties, including assignment, opening, removal and completion choices, may depend on the entire history.

**Theorem 1 (target trigger).** Fix any $k\ge5$ and any finite $A\ge1$. Suppose a policy leaves the centers unchanged whenever they still satisfy $A$-PF. When they fail, allow **any** proposed site and any of the three rules, even switching between them. An adaptive insertion sequence in a fixed finite metric defeats the guarantee of $A$-PF at all times.

**Theorem 2 (fresh exact trigger).** Fix any $k\ge3$ and finite $A\ge1$. Change the centers precisely when an arrival belongs to a blocking coalition at factor one. Add any site witnessing such a coalition and apply any of the three rules. The rule may change at every swap. Old blocks created by an earlier removal need no response on unrelated arrivals. An adaptive insertion sequence in a fixed finite metric forces a violation of $A$-PF. At each triggered step there is just one witness whose strict supporters include the arriving voter. Its support rises from $h-1$ to $h$ at unchanged quota.

Section 3 proves Theorem 1 using the five-center framework of Section 2. Sections 4–5 give alternative five-center constructions for the fresh exact trigger when the rule is fixed. Section 6 extends these examples to distinct locations and larger budgets. [Section 7](#7-three-centers-under-the-fresh-exact-trigger) proves Theorem 2 in full with a common construction for all three rules.

Both theorems allow distinct voter locations and force the initial set even under the claimed approximate guarantee. They address reactive updates. Neither proof imposes a restriction on other algorithms, such as those making proactive swaps. Intermediate triggers or a policy that reopens old exact blocks can require different arguments. The adversary observes center sets. Against any particular deterministic policy its choices give a fixed sequence. Against randomized choices it works path by path with feedback.

## 2. The two copies

First take $k=5$. Use two disjoint copies of a local metric, each with feasible sites $o,z_0,\ldots,z_{m+1}$, and one isolated feasible site $b$. The positive integer $m$ will depend on the desired factor. Voter locations other than the specified sites are infeasible. All distances between components are the same large constant. Begin with one seed voter on $b$ and one on each $z_0,z_1$ in the two copies. Quota one and the zero distances force those five centers. In the counts below, several voters may temporarily occupy the same location. Section 6 separates them.

At progress $u$ a copy holds $z_u,z_{u+1}$. The fifth center is $b$ or one predecessor $z_{u-1}$ in a copy with positive progress. Call a copy **ready** if it does not hold its predecessor. At least one copy is ready.

* If a ready copy has progress $m$, stop.
* Otherwise advance any ready copy by one, leaving the other to wait. Let $w$ denote the planned new progress in each copy. The proposed site in the advancing copy is $z_{w+1}$. Call $z_w$ the main site and $z_{w+1}$ the next site in each copy.

We will force the two mains and the two next sites to survive. The two remaining possibilities for the fifth center are the newly created predecessor and the old fifth center. The latter, if local, was in the waiting copy. Hence the invariant persists. Both progress values stay at most $m$, and their sum increases by one. Termination occurs within $2m$ stages.

## 3. A single construction for the target trigger

Take $m=\lfloor A\rfloor$ and $r_j=j+1$. In a copy put vertices $x_0,\ldots,x_m$ and use shortest paths on the edges

$$
d(x_s,o)=1,\qquad d(x_s,z_j)=r_j+\tfrac32\,{\bf1}_{s>j}.
$$

Distinct $x$ vertices are distance two apart through $o$. A detour to another $x$ saves at most $3/2$ on the last edge. For distinct sites $z_i,z_j$ the distance is $r_i+r_j$, and $d(o,z_j)=1+r_j$, attained through $x_0$. The cross distance $100(m+2)$ exceeds every component diameter.

Add two voters at $x_0$ in each copy and one more at $b$. All still have a favorite selected. The $x$ voters of a copy will be called its core. We start at $n=5g$ with $g=2$, with $g$ core voters per copy including a voter at $x_0$. At a stage boundary every missing feasible site has fewer than $g$ residents and no $z_j$ above the current pair has ever received a voter.

### The schedule

Set $h=10g$. Call the advancing next site pending. It has no residents. Both mains and the waiting next are already selected.

1. Add $g$ residents at each main and $15g$ at the waiting next. The population is $22g$.
2. Add $g$ residents at the pending site.
3. Repeat $9g$ times. Add one voter at $x_w$ in each copy, then one resident at the pending site.

All additions occur individually. After the round that brings each core to size $i$, the pending site also has $i$ residents and $n=2h+3i$. The last arrival makes $n=5h$.

### No early update

Before the swap each copy has a selected index at most $m-1$. Indeed a copy already at $m$ must still have a predecessor. These observations bound every possible strict improvement.

* A resident of an omitted $z_j$ pays at most $r_j+m$. Every other feasible site costs at least $r_j+1$, and $r_j+m\le m(r_j+1)$. Only the resident's own site can improve the cost by a factor strictly greater than $A$. A missing $b$ has all other options tied.
* A voter at $x_0$ pays at most $m$ and has no such improvement. At $x_s$ for $s>0$ the cost is at most $m+3/2\le2m$ for $m\ge2$, and every $z$ costs at least two. For $m=1$ both copies still contain $z_0,z_1$ before any nonterminal swap, so $x_1$ pays at most two. Only the local $o$ can attract core voters, and it attracts strictly fewer than the core size.

The old missing sites keep fewer than $g$ residents. For the initial $p\le g$ arrivals at the pending site the population is $22g+p>5p$. In round $i$ the population after its first core arrival is $2h+3(i-1)+1>5(i-1)$, so both cores have size at most the current quota even during the round. At its end $2h+3i>5i$ whenever $i<h$. Thus the pending group also remains below quota until the last arrival. These inequalities exclude every early block, including those unrelated to the new voter.

At the last arrival the only block is the pending group. Every successful output must contain its site, since its $h$ residents pay zero there. This determines the proposed site even though we allowed an arbitrary proposal.

### Why four sites must remain

In a temporary pool, a site is protected if some radius $r$ puts a full quota of voters within $r$ of that site and strictly beyond $r$ from every other pool site. The voters are unique assignments under LSC. In either capture procedure none of them can be removed by another site through radius $r$. Until their site opens they also prevent early termination, so their site must open. This works even if an opening removes exactly one quota.

Each main has $g$ fresh residents and $9g$ new core voters at $x_w$. Use radius $r_w$. A predecessor costs $r_w+1/2$ at $x_w$, and the next costs $r_w+1$. From the main itself all rival distances also exceed $r_w$. Both next sites have at least $h$ new residents, protected at radius zero.

The four sites are therefore retained. All new site residents were added to sites that survive. Any omitted site has at most the entire old population $5g<h$ as residents. The two cores have size $h$ and each still includes $x_0$. This proves the boundary conditions with $g$ replaced by $h$.

At termination the ready copy has only $z_m,z_{m+1}$ locally. Its whole core, a full quota, pays at least $m+1>A$ while paying one at $o$. This proves Theorem 1 for five centers.

## 4. Fresh exact blocks under LSC

An arrival can strictly prefer a site even when the improvement falls far short of the target. For this reason the fresh exact rule needs a different construction. We put the entire core in place **before** any swap. The later arrivals never want the origin, even if old voters do.

In Sections 4–5 fix any integer $m\ge1$, let $R=20(m+2)$ and $e=1/(8(m+2))$. Cross distances are $100R$. Preparation ends at $5H$ voters. Each stage $t=1,2,\ldots$ adds five voters, so its quota is $h=H+t$ throughout. The last addition triggers the swap.

For LSC take $H=4m+6$, $c=H/2-1$ and $r_i=3/4+i/8$. Use a shortest-path metric with the following local edges. The remainder modulo three is taken in $\{0,1,2\}$.

| Endpoints | Length |
| --- | --- |
| $x_j,o$ for $0\le j\le2$ | $1$ |
| $x_j,z_i$ | $r_i+((j-i)\bmod 3)/4$ |
| $y_p,z_i$ for $p=0,1$ | $R+1/2-ie$ if $i\bmod 2=p$, otherwise $R+1$ |
| $f_j,z_i$ for $2\le j\le m+1$ | $R$ if $i=j$, otherwise $R+1/4$ |

Each $x$ is at least $3/2$ from another $x$, so a detour cannot save enough on the last edge to a site. Distinct $z$ sites are at least $3/2$ apart, exceeding the variation in the edges from any $y$ or $f$. Those edges too are shortest. Reaching $o$ from $y$ or $f$ costs more than any of their incident edges. For distinct $z_s,z_i$ the distance is between $r_s+r_i$ and $r_s+r_i+1/4$. For the upper bound take a path through the phase of one endpoint, choosing the endpoint that makes the other penalty at most $1/4$. Consequently an abandoned seed never strictly prefers a site beyond the current pair to its first member.

For three consecutive sites the core distances, after subtracting $r_w$ and multiplying by eight, are

| Phase modulo three | $z_{w-1}$ | $z_w$ | $z_{w+1}$ |
| --- | ---: | ---: | ---: |
| $w-1$ | $-1$ | $4$ | $3$ |
| $w$ | $1$ | $0$ | $5$ |
| $w+1$ | $3$ | $2$ | $1$ |

The minima in the three rows are distinct. With only the first two sites selected, only phase $w+1$ strictly prefers the third, and none prefers any later site. With just the last two selected the matching phases still support both uniquely.

**Preparation.** After the five seeds add a second voter at $b$ and $c$ voters at each of $x_0,x_1$ in each copy, all with a selected favorite. Add $c$ voters at $x_2$ in each copy in paired rounds. At the first arrival of round $i$ the population is $4c+5+2i>5i$. Only phase two can be dissatisfied, and different copies want different local sites.

Add $H/2$ voters at each $y_p$ in each copy in rounds of four, first the two odd locations and then the two even ones. Only $z_2$ among future sites can attract core voters, at most $c$ in its copy. The first odd arrival of round $i$ gives $3H+4i-3>5i$ voters. The first even arrival gives $3H+4i-1>5(c+i)$. Thus no exact block forms. The total is now $5H$.

**Stage.** Add one voter at each of the four $y_p$ locations. Each group now has $h-c-1$ voters. Its arrival prefers only later sites of its parity. At most $c$ core voters can join for any one such site. Older $f$ voters, the seeds and the other parity cannot join. This leaves at most $h-1$ supporters.

Insert one voter at $f_{w+1}$ in the advancing copy. Only $z_{w+1}$ improves this voter. It now has exactly $h$ strict supporters, including the matching phase and parity groups. In the temporary pool, each main and next has $c$ unique core assignments, $h-c-1$ unique parity assignments and its own seed or $f$ voter. The four sites survive LSC.

In a terminal ready copy all $3c=H+2m\ge h$ core voters pay at least $3/4+m/8$ and have distance one to $o$. This tends to infinity.

## 5. Fresh exact blocks under both capture rules

Now take $H=6m+6$ and $r_i=3/4+i/2$. Use the local edges below.

| Endpoints | Length |
| --- | --- |
| $x_s,o$ for $0\le s\le 2m$ | $1$ |
| $x_s,z_i$ | $r_i+(3/4){\bf1}_{s>i}$ |
| $y_j,z_i$ for $0\le j\le m$ | $\max(r_j,r_i)$ |
| $u,z_i$ | $R+1/8-ie$ |
| $f_j,z_i$ for $1\le j\le m+1$ | $R$ if $i=j$, otherwise $R+1/4$ |

Here $u$ denotes a voter location. Distinct $x$ or $y$ vertices are separated by at least $3/2$. The final edge into $z_i$ costs at least $r_i$, so detours from $x_s$ cannot shorten its edge. From $y_j$ the first edge also costs at least $r_j$. Distinct $z_s,z_i$ are exactly $r_s+r_i$ apart through $x_0$, which also gives the lower bound $3/2$ needed to verify the remote $u,f$ edges. These remote voters again find $o$ farther than every $z_i$.

**Preparation.** Retain the five seeds. Bring $b$ to $H-4m-4$ voters. In each copy add a voter at $f_1$ and $H-1$ at $x_0$. These arrivals have selected favorites. The population is $3H-4m>5(2m+1)$. In each copy put one voter at every $x_s$ for $1\le s\le 2m$ and one extra at $x_2$. These $2m+1$ voters can improve only at $o$, since $z_0$ costs $3/2$ and every later site beyond the pair costs at least $7/4$. The population becomes $3H+2$. Add $H-1$ voters at $u$ per copy in paired rounds. The first arrival in round $i$ gives $3H+1+2i>5i$, so no exact block arises.

**Stage.** Add one voter at $b$, one at $y_w$ in the waiting copy, one at $u$ in each copy, then one at $f_{w+1}$ in the advancing copy.

* A missing $b$ has only $h-4m-4$ potential supporters. The new helper at $y_w$ has a favorite selected.
* With a current pair $z_a,z_{a+1}$ no core voter prefers any later $z_i$, since $r_a+3/4<r_{a+2}$ where that site exists. All older helpers have indices at most $a$ and cannot prefer such a site either. An old $f$ voter or abandoned seed never joins an advance.
* The $u$ voters prefer precisely the later sites, with at most $h-1$ such voters per copy. Only the last arrival completes a fresh block, at its unique favorite $z_{w+1}$.

**The first opening in each copy.** With new progress $w$ there are $t-w$ helpers in the copy, all of index at most $w$. By radius $r_w$ the main sees every helper and exactly the core indices through $w$. These core voters number $H+w-{\bf1}_{w<2}$. Add its own seed when $w<2$ to get exactly $H+w$ voters besides the helpers, hence $h$ in all.

The predecessor, if present, cannot reach $x_w$ by then since $r_{w-1}+3/4>r_w$. Its own seed and core together give at most $H+w-1$, so even with all helpers it falls short. Neither site reaches a non-own seed by this time since the minimum added radius $3/4$ exceeds the step $1/2$. The next site cannot yet touch any core voter or helper. Thus the main must open, with its full group untouched.

**The second opening.** Outside $u$ the copy has

$$
(H+2m)+2+(w+1)+(t-w)=h+2m+3
$$

voters, counting the core, seeds, $f$ voters and helpers. After the first opening at most $2m+3<h$ remain outside $u$. The next site reaches its own $f_{w+1}$ at radius $R$ and its $h-1$ voters at $u$ at radius $R+1/8-(w+1)e$, strictly between $R$ and $R+1/4$. It reaches both groups before any rival. The predecessor cannot open sooner, and a growing main cannot sweep either group first. This forces the next opening in both versions, even if it takes only a quota from a larger set. Each pending required opening has a full untouched group, precluding early termination. All these radii are below the cross distance.

At termination the ready copy has $H+2m\ge h$ core voters at cost at least $3/4+m/2$ with distance one to $o$. This proves the remaining unbounded ratios.

## 6. Distinct points and every larger budget

Keep the original seeds at their sites. Give each later voter a private pendant edge of a common positive length $\eta$ from its listed location. Feasible sites do not change. Choose the metric in advance by reserving a leaf for each possible arrival index and location through the finite horizon.

In Section 3 take $\eta<\min(1/4,(m+1-A)/(A+1))$. Every nonseed comparison adds $\eta$ to both distances. This preserves all nonimprovements at factor $A$. Pending voters still force their site, since the nearest alternative costs at least $2+\eta>A\eta$. The protected groups contain only new voters, so their radii increase by $\eta$. The terminal ratio is at least $(m+1+\eta)/(1+\eta)>A$.

In Sections 4–5 choose $m$ large enough for the required ratio, then take $\eta<e/4$ sufficiently small to keep it. Exact preferences persist. For capture, use $r_w+\eta$ in the first opening calculation. A seed at its own site is already present and every non-own seed remains beyond this radius at the main and predecessor. The next site may have its own seed but still cannot open early. Both remote contact radii in the second opening calculation increase by $\eta$, preserving their strict order.

For $k>5$ add $k-5$ mutually distant isolated feasible sites, each with one initial seed. Immediately after **every** base arrival increasing the five-site quota, starting with the sixth base voter, add one voter at each extra site. If the base population is $5q+j$, $1\le j\le5$, then immediately after the first arrival of that block the padded population is $kq+1$. After padding it is $kq+(k-5)+j$. The quota throughout is $q+1$. All padding arrivals have selected favorites, and no cross-component improvement arises. During a swap the base size is a multiple of five, and each extra site has a quota of its own voters, uniquely assigned and protected by radius $\eta$. Thus all extra sites survive. The five-center arguments apply unchanged.

### A second proof for the target trigger

The [formal proof](../../lean/PaddedDefeat.lean) uses a different way to separate voters and schedule extra arrivals. It is useful because a response in the larger instance can be compared with the five-center game after **every** base insertion.

In the integer metric of [ClusterGame.lean](../../lean/ClusterGame.lean), distances are twice those of §3. Write $t=k-5$, $N=m+1>A$, and let $L$ be twice the cross distance in integer units. Every valid base distance is at most $L$. Add $t$ extra sites, setting every distance involving an extra site and a different point to $L+1$. Denote the resulting metric by $\delta$. Replace each location $p$ by copies $(p,i)$ for $0\le i\le H$, with distance
$$
 d'((p,i),(q,j))=\max\{N\delta(p,q),{\bf1}_{i\ne j}\}.
$$
This is a metric by the coordinatewise triangle inequalities. Only the tag-zero copies of feasible sites can be centers. Start all seeds at tag zero and give each later arrival a fresh positive tag.

Suppose the committee consists of the five old centers and all extras. For a base voter, every positive distance to an old site is multiplied by $N$ and a zero distance becomes at most one. Thus strict comparisons at factor $A$ are preserved. In the zero cases use $1\le A<N$. Extra sites are farther than all old ones. An extra voter already has a nearest site selected and contributes to no block. A protected base group at integer radius $r$ stays protected at radius $\max\{1,N\min(r,L)\}$ because every rival old site was strictly farther and every extra site is at distance $N(L+1)$.

At base population $n$ give every extra site $q=\lceil n/5\rceil$ voters. The new population $n+tq$ has quota $q$. Before a base insertion that raises the quota, first add one voter at each extra site. These steps leave all earlier support counts unchanged while increasing the population, so the target trigger forces the policy to keep its centers. At the next base response each extra site again has a full quota. Omitting it would leave all its voters paying at least $N$ instead of at most one. Hence a fair response contains every extra site. Removing them gives a fair five-center response satisfying the protected-site condition of §3. The proof only needs this condition and does not require reconstructing an assignment or capture trace in the smaller game. A proposal at an extra site already in the committee can only keep the old set. For any other proposal every protected base site survives by the radius argument.

For completeness, one finite tag bound $H$ works for **all** responses. Call a base position sustainable if for arbitrarily large $H$ there is a representation with distinct voters, tags at most the represented population size and no finite adversarial defeat. A sustainable position is legal and fair. For any next base voter, request representations with $H\ge n+tq+t+1$. The old tags are at most $n+tq$, so this leaves room for all $t+1$ possible new tags. At each insertion a response avoiding finite defeat exists, since otherwise that insertion witnesses defeat. The projected replies range over a finite set of five-center committees. Some reply works for arbitrarily large $H$, so its successor is sustainable too. This would give a winning collection of base positions if the initial position were sustainable, contradicting §3. Thus for all sufficiently large $H$ the forced initial position admits a finite defeat. The adversary can use feedback, while the finite metric is fixed in advance.

### From the deletion rules to the formal game

The [padded game](../../lean/PaddedGame.lean) permits a superset of the stated responses. Every LSC deletion supplies a nearest assignment under which the dropped center has fewer than a quota of assignments. Every GCCC execution supplies a trace of removed voter groups with their capturing centers. Each such center is kept. Immediately before a capture at radius $r$, no omitted site has a quota among the remaining voters at a radius strictly smaller than $r$. Otherwise it would already have opened. This remains true as voters are removed during a tie. In the growing version record later captures by already open sites as additional steps. As distances are integers, one may use the greatest distance of a captured voter in each nonempty step. Any uncaptured residue has fewer than a quota of voters, including after $k$ openings since each opening captures at least one quota. The formal retention argument uses only these conditions, allowing ties and arbitrary completion.

## 7. Three centers under the fresh exact trigger

We prove Theorem 2 independently of Sections 2–6. Fix any finite $A\ge1$. Start with $k=3$. Two copies each need one center, leaving one spare. In each copy three of four groups favor the next site. The identities of those three groups rotate for LSC. For both versions of GCCC the same three groups supply the opening at every step. We prove both retention bounds at every swap, so the policy can switch rules after seeing the proposal.

### The metric

Set
$$
m=\lfloor101A\rfloor,\qquad c=10m+1,\qquad H=3c+1,\qquad
r_i=60+i,\qquad R=100(m+2).
$$
Each copy has feasible sites $o,z_0,\ldots,z_m$. A third component consists of a single feasible site $b$. In a copy use indices $0\le i,d,w\le m$ and phases $p\in\{0,1,2,3\}$. Write
$$
L_p(i)=r_i+2((p-i)\bmod 4)
$$
with residues in $\{0,1,2,3\}$. From $i$ to $i+1$ the value falls by one in the three phases $p\not\equiv i\pmod4$. In the remaining phase it equals $r_i$ at $i$, strictly below its value at every later index.

Use shortest paths in an undirected graph in each copy. Join $z_0$ to each $z_i$ for $i>0$ by an edge of length $r_i$. Join each of four core locations $x_p$ to $o$ by an edge of length 100. The table gives all remaining edges, one from each listed location to each $z_i$.

| Location | Edge length to $z_i$ |
| --- | --- |
| Core $x_p$ | $L_p(i)+10\mathbf 1_{\{p=3\}}$ |
| Helper $y_{p,d}$ | $L_p(\max\{i,d\})$ |
| Special $f_w$ | $r_w+7$ if $i<w$, $r_w$ if $i=w$, $r_i+6$ if $i>w$ |
| Remote $u$ | $R-i/(m+1)$ |

Every edge entering $z_i$ costs at least $r_i$, which proves the $z_0$ links are shortest. A detour to $z_i$ from $x_p,y_{p,d},f_w,u$ costs at least $r_i$ plus $60,r_d,r_w,R-1$, respectively, by its last and first edges. These bounds exceed the corresponding direct lengths, which are at most $r_i+16,\max\{r_i,r_d\}+6,\max\{r_i,r_w\}+7,R$. Every path to $o$ from another vertex ends with an edge of length 100. Thus the core edges to $o$ are shortest, and distances to $o$ from $y_{p,d},f_w,u$ are at least $r_d+100,r_w+100,R+99$, respectively. Every vertex lies within $R$ of $z_0$ (use $x_0$ for $o$). Hence setting every distance between different components to $100R$ gives a metric.

### Preparation and choice of copy

Start with one seed at each $z_0$ and one at $b$. Quota one forces all three sites even for $A$-PF, since each seed can obtain cost zero. Bring $b$ to $c+1$ voters. Place $c$ voters at each $x_p$ in each copy, filling both phase-zero groups first. These first groups and the voters at $b$ have selected favorites. Insert the remaining core voters in $3c$ paired rounds, one per copy per round. Each core voter pays at most $76<100$ at $z_0$. During round $i$ at most $i$ voters per copy can support a missing local site, and the first arrival brings the population to $3c+2+2i>3i$. Thus no change occurs. The population is now $9c+3=3H$.

In each copy maintain a progress index $a$, initially zero, with $z_a$ selected. The spare is $b$ or the immediate predecessor $z_{a-1}$ in one copy with $a>0$. Call a copy **ready** if it has no selected predecessor. At least one is ready. Stop as soon as a ready copy has progress $m$. Otherwise choose one ready copy to advance. In each copy let $j$ be its planned index, equal to $a+1$ in the advancing copy and $a$ in the waiting copy. We will force retention of both planned sites.

### The unique fresh witness

Stage $t\ge1$ starts at population $3(h-5)$ and ends at $3h$, where $h=H+5t$. After insertion $\ell$ of this stage the quota is $h-5+\lceil\ell/3\rceil$. In each copy let $d$ be the least selected index at the start, equal to $a$ if ready and $a-1$ otherwise. Call $d$ the anchor of this stage's helper batch. Insert one voter at a time in the following order.

1. Add one voter at $b$.
2. In four paired rounds add one voter per copy per round, visiting each $y_{p,d}$ once in that copy. Start each copy with $p\equiv a\pmod4$.
3. Add one voter at $f_j$ in the waiting copy.
4. In two paired rounds add one voter at $u$ per copy per round.
5. Add one voter at $f_j$ in the advancing copy.

Voters in a copy always have a closer local center than any outside site. If $b$ is missing, its residents tie at all outside sites and only they want $b$. Even after the first insertion their count $c+1+t$ falls short of $h-5$ by $2c+4t-5>0$.

A new helper pays at most $r_d+6$ at the selected $z_d$. Every earlier index ties $z_d$ for this helper, and there is no index strictly between $d$ and $a$. The waiting special has its favorite selected. The remote arrivals pay at most $R$ and can improve only at indices above $a$. By the distance bounds none of these arrivals wants $o$. Older voters may already form exact blocks there. Only witnesses whose strict supporters include the arrival matter here.

In each copy consider any index above $a$. At most $3c$ core voters and three helpers from each earlier batch support it. Indeed every old anchor is at most $a$ by monotonicity of progress, so phase $a\bmod 4$ in each batch cannot improve over $z_a$. Every earlier special has label $w\le a$ and pays at most $r_a$ if $w=a$ or $r_a+6$ if $w<a$. A later index costs more. The seed at $z_0$ cannot improve either. Counting all earlier remote voters gives the upper bound
$$
3c+3(t-1)+2(t-1)=h-6.
$$
During helper round $s$ at most $s-1$ new helpers per copy can join, since the first phase cannot improve at any later index. Thus the four successive upper bounds are $h-6,h-5,h-4,h-3$, strictly below the respective minimum quotas $h-4,h-3,h-3,h-2$. The waiting special at insertion 10 adds no later support. During the two remote rounds the bounds rise to $h-2$ and $h-1$ against quotas $h-1$ and $h$. No fresh block has occurred.

The advancing copy still has only $z_{j-1}$. Its final arrival pays $r_j+7$ there. All earlier indices tie that cost, all indices above $j$ cost at least as much, and $o$ costs at least $r_j+100$. Only $z_j$ improves, at cost $r_j$. Just before this arrival exactly three phases in the core and in each of the $t$ helper batches prefer $z_j$, since all anchors are at most $j-1$. Together with the remote voters these give exactly
$$
3(c+t)+2t=h-1
$$
supporters. Insertion 15 raises this to $h$ at unchanged quota $h$. The unique fresh witness is therefore the proposed $z_j$ in the advancing copy.

### Retention in both copies

Fix either copy. The only possible local competitor of $z_j$ in the pool is its predecessor, which can occur only for $j>0$.

**LSC.** Without a competitor all $1+4c+7t$ local voters are uniquely assigned to $z_j$, more than a quota. With a competitor, every helper batch has anchor at most $j-1$. For the advancing copy this follows from its starting progress. For the waiting copy, batches formed below progress $j$ satisfy the bound automatically. At progress $j$ an anchor of $j$ would mean the predecessor had already disappeared. It could never reenter while progress stayed at $j$, since each earlier proposal added only the next site in the copy then advancing. This proves the bound for old batches as well as the current one. Thus three phases of the core and of every batch strictly prefer $z_j$ to its predecessor. All $2t$ remote voters and at least the current special also strictly prefer $z_j$. These $3(c+t)+2t+1=h$ unique assignments force retention.

**Growing and truncated GCCC.** Use radius $\rho_j=r_j+6$. At $z_j$ this ball contains the seed, the $3c$ core voters of phases $0,1,2$, all $4t$ helpers and all $t$ specials. Indeed every anchor and every special label is at most $j$, and older specials with smaller labels lie exactly on the boundary. The seed is at distance zero for $j=0$ and $r_j$ otherwise. Phase 3 and the remote voters lie outside. The count is exactly
$$
1+3c+4t+t=h.
$$
A predecessor misses phase 3 even at this radius, since $r_{j-1}+10=r_j+9$. It also misses the remote voters and at least this stage's special, at distance $r_j+7$. Thus its ball has at most $h-1$ voters even before any removals.

Consequently in any capture trace the predecessor cannot open through radius $\rho_j$, and no outside site can reach a local voter through that radius. Until $z_j$ opens, its entire quota remains available up to and including $\rho_j$, even during ties or further captures by already open sites. A first capture at a strictly larger radius with $z_j$ still unopened would therefore pass over a full quota at a smaller radius. The process cannot stop earlier with fewer than a quota left. Nor can it exhaust the budget while these voters remain, since each opening removes at least $h$ distinct remaining voters and the population is $kh$. Hence $z_j$ opens by $\rho_j$ and survives every completion.

### Termination, larger budgets and distinct voters

Both planned sites survive. The remaining place goes to the previous spare or to the old site of the advancing copy, preserving the invariant. Each stage increases the sum of the progress indices by one. By stage $2m$ both would have reached $m$ and at least one would be ready, so termination occurs by then. In the terminal ready copy the only local center is $z_m$. There are
$$
4c=H+10m\ge h
$$
core voters in this copy, each paying at least $60+m$ with the option of paying 100 at $o$.

For $k>3$ add $k-3$ singleton components like $b$, each with one feasible site and one seed. Start with all $k$ seeds, again forcing the initial set. Group the subsequent base arrivals in triples. Starting from base size $3q$ and total size $kq$, the first base arrival gives total size $kq+1$. Immediately insert one voter at each extra site. After padding and at each position $s=1,2,3$ of this triple the total is $kq+(k-3)+s$. Throughout the triple, including the padding, the quota is $q+1$. Each padding voter has a selected favorite. Every swap occurs at the end of a triple, with exactly $h$ voters at each extra site. They uniquely select that site under LSC and force it to open at radius zero under either capture rule. Thus all extra sites stay selected, and the two-copy argument applies at every stage.

Finally take $\eta=1/2$ for distinct voter locations, or $\eta=0$ to leave the construction unchanged. In the distinct version keep all seeds fixed and attach a private leaf of length $\eta$ for each possible postseed arrival time and listed location through population $k(H+10m)$. Leave the feasible set unchanged. This fixes a finite metric before any response. Each nonseed voter gains $\eta$ in distance to every candidate, preserving all exact comparisons. Extra sites open by radius $\eta$. In each copy use radius $\rho_j+\eta$ for capture. Both local candidates, when present, already counted the only local seed at $\rho_j$, and no outside seed enters. All nonseed memberships at the shifted radius are unchanged, so the same capture argument holds. The terminal core voters obtain a ratio of at least
$$
\frac{60+m+\eta}{100+\eta}>A,
$$
since $m=\lfloor101A\rfloor>101A-1$ and $100+\eta\le101$. Thus $o$ blocks at factor $A$ after the update even with distinct voters and arbitrary switching.

### Formal scope of the three-center proof

[ThreeCenters.lean](../../lean/ThreeCenters.lean) establishes the phase inequalities, the support and opening counts, and the quota margins. The two local retention tests require a quota of unique nearest assignments, and a ball reaching quota such that each rival ball at the same radius either falls short or is disjoint. The capture proof permits later sweeps by an opened center. All distances used at a swap are rational and can be multiplied by $2(m+1)$ to use integer radii for $\eta=0$ or $1/2$. In particular every capture can be recorded at the largest distance it takes, as in Section 6.

The theorem `ThreeCenters.reduced_loss` gives a finite adaptive strategy against every response satisfying these tests on the three-center state space. It chooses $m$ before any response and includes the terminal quota and strict loss. Theorem `Position.certified_reply` projects a retained triple to a legal step. The two possible spare choices are both defined by `Position.replies`. Neither needs to be attainable for a particular tie policy.

[CaptureGames.lean](../../lean/CaptureGames.lean) proves both theorems from the initial population through a forced fairness violation. The [formal construction](FORMAL.md) specifies its direct integer metric and its exact order of arrivals. It puts each refill before the three base arrivals and interleaves the preparation triples. It proves the retention tests on the actual populations. Both proofs cover nearest assignments and least-radius capture events, including arbitrary orders at a tie and later sweeps. The alternate shortest-path metric in this section illustrates the argument independently.

## 8. What the finite tests check

[The checker](verify.py) uses integer shortest paths and exact fractions. For the target trigger it tests both orders of paired arrivals and branches over every choice of ready copy and surviving extra. Within repeated batches the quantity $5s-n$ for a fixed site's strict support $s$ is affine in the repetition count, so checking the endpoints of each phase suffices. For the five-center fresh exact examples it checks every arriving voter's improving alternatives, counts unique assignments or follows the capture radii, and explores both possible extras after the four necessary survivors are certified. This can explore responses broader than a specific implementation allows. The general results follow from the arguments above.

For Section 7 the checker computes shortest paths and tests the strict support of every improving alternative for the arriving voter. It tests the two retention bounds and branches over each ready copy and both spare choices. The default covers $m=1,2,3,4$ for three centers with and without distinct leaves and for five centers with leaves. In each layout this visits 9, 65, 361 and 1,793 history nodes respectively, counting initial and terminal nodes. A separate $m=42$ check follows just one path through the enlarged set of replies and verifies the terminal lower bound $205/201$. Three negative controls change an edge, an arrival and a capture radius. These are finite tests of the construction. No conclusion about unbounded loss depends on extrapolating them.
