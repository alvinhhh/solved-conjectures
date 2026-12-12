# Five centers suffice for unbounded loss

[Question, sources and verification](README.md) · [Finite tests](verify.py)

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

**Theorem 2 (fresh exact trigger).** Suppose an arrival triggers a change precisely when it belongs to a blocking coalition at factor one. Add a site witnessing such a coalition and apply the specified rule. Old blocks caused by a previous removal need not trigger changes on unrelated arrivals. For each of LSC, growing GCCC and truncated GCCC separately, and every fixed $k\ge5$, the worst-case approximation factor is unbounded. At each triggered step the newly supported site is unique and its number of strict supporters rises from $h-1$ to $h$.

The two constructions allow distinct voter locations and force the initial set even under the claimed approximate guarantee. They address reactive updates. Neither proof imposes a restriction on other algorithms, such as those making proactive swaps. Intermediate triggers or a policy that reopens old exact blocks can require different arguments. The adversary observes center sets. Against any particular deterministic policy its choices give a fixed sequence. Against randomized choices it works path by path with feedback.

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

In both remaining constructions fix any integer $m\ge1$, let $R=20(m+2)$ and $e=1/(8(m+2))$. Cross distances are $100R$. Preparation ends at $5H$ voters. Each stage $t=1,2,\ldots$ adds five voters, so its quota is $h=H+t$ throughout. The last addition triggers the swap.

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

## 7. What the finite tests check

[The checker](verify.py) uses integer shortest paths and exact fractions. For the target trigger it tests both orders of paired arrivals and branches over every choice of ready copy and surviving extra. Within repeated batches the quantity $5s-n$ for a fixed site's strict support $s$ is affine in the repetition count, so checking the endpoints of each phase suffices. For fresh exact triggers it checks every arriving voter's improving alternatives, counts unique assignments or follows the capture radii, and explores both possible extras after the four necessary survivors are certified. This can explore responses broader than a specific implementation allows. The general results follow from the arguments above.
