[Question and checks](README.md)

# One exchange suffices for incremental proportional fairness

## 1. Statement and proof strategy

Consider the [incremental model of Micha, Panda and Varsamis, §2, p. 5](https://arxiv.org/pdf/2612.10239v1#page=5) and their [question in §7, p. 25](https://arxiv.org/pdf/2612.10239v1#page=25). Fix a metric space $(X,d)$, a set $F\subseteq X$ of feasible sites and a positive integer $k\le |F|$. Agents arrive one at a time. Under set insertion, adding a point already present leaves the state unchanged. The proof also allows distinct agents at coincident locations. Index the agents by arrival and write $x_i$ for the location of agent $i$. For a set $P$ of $k$ open sites write $d(x,P)=\min_{p\in P}d(x,p)$.

We use the minimum convention for feasible balls. For each finite nonempty set of agents $T$, the minimum of $\max_{i\in T}d(x_i,z)$ over $z\in F$ is attained. This includes a closest feasible site for a singleton. All balls are closed. The convention holds automatically for finite $F$.

**Theorem.** A deterministic online algorithm can maintain exactly $k$ open sites with at most one exchange per insertion and guarantee $(1,51603)$-proportional fairness. At every nonempty prefix of length $n$, for every coalition $S$ of size at least $h=\lceil n/k\rceil$ and every $y\in F$, some $i\in S$ satisfies

$$
d(x_i,P)\le 51603\,d(x_i,y).
$$

An exchange removes one old site and opens one new site. In a finite metric with explicitly given sites and distances, the algorithm takes polynomial time.

The algorithm keeps auxiliary balls at several population thresholds. Their sites can change freely. To choose the actual open sites, we group the auxiliary information into three layers and cover the resulting vertices by directed paths. A single open site serves the whole of a path. Two facts make the exchange bound possible.

* When the quota changes, we can transform each old path into at most one path served by the same site. All vertices created by the subsequent insertion fit on one additional path.
* We can then reduce the number of paths to at most $k$ without creating any new path starts. This reduction uses a matching and a count of the agents represented on each layer.

### Demands

At arrival $j$, write $h_j=\lceil j/k\rceil$. For every $h_j\le m\le j$, choose a minimum-radius feasible ball containing agent $j$ and at least $m-1$ earlier agents. Equivalently, minimize the enclosing radius over the finitely many $m$-subsets of the prefix containing $j$. Fix one such subset as the **support** and keep its site and radius $(y,R)$ as demand $(j,m)$. Overlap of supports always means a common agent index. We keep the demand until $m<h$, even if it temporarily requires no vertex of its own. There are at most $n(n+1)/2$ demands.

**Lemma 1.** It suffices to guarantee $d(y,P)\le 51600R$ for every retained demand $(y,R)$.

**Proof.** For an eligible coalition $S$ and alternative $a\in F$, put $m=|S|$, $j=\max S$ and $D=\max_{i\in S}d(x_i,a)$. Since $h_j\le h\le m$, demand $(j,m)$ was created and is still retained. Its support may differ from $S$, but both contain $j$, and $S$ was an available choice. Thus $R\le D$ and $d(a,y)\le D+R$. For a member $i$ attaining $D$,

$$
d(x_i,P)\le D+(D+R)+51600R\le 51603D.
$$

This also gives distance zero when $D=0$. $\square$

### Order of updates

Begin with any $k$ feasible sites, no agents, no auxiliary records and $h=1$. Process any initial population in a fixed order before reporting the initial solution. For every arrival, including those used in initialization, first change the quota to its new value on the **old population**, expiring all demands of size below it. Then insert the agent at that quota. We complete the path update for the quota change before processing the insertion. At both stages, with $n$ denoting the number of agents present at that stage, $n\le kh$.

## 2. Auxiliary records at fixed thresholds

We use the group replacement rule of Micha, Panda and Varsamis (§5) with a factor of two, keeping the groups as auxiliary records. For each power of two $q\ge 1$, independently maintain records with pairwise disjoint supports of size $q$. Each record has a fixed support, feasible site, enclosing radius and birth index. A record is live from its creation until its deletion. There are no records for $q>n$. Quota changes leave these families untouched.

On inserting agent $j$ with $j\ge q$, choose a minimum-radius feasible ball containing $j$ and $q-1$ earlier agents, with a support of exactly these $q$ agents. Write $w,s$ for its site and radius. Use the same minimization even when $q<h$. If an overlapping record has radius at most $2s$, leave the family unchanged. Otherwise delete all overlapping records and insert the proposed record with birth $j$. This preserves disjointness. Each deleted record has the newly inserted record as its successor.

**Lemma 2.** A record of radius $u$ has, at any later stage, a live successor of the same threshold with radius at most $u$ and site within $3u$ of its original site. We include the record itself if still live. Moreover, every feasible ball of radius $R$ containing at least $q$ agents has a live $q$-record of radius at most $2R$ with site within $12R$ of the ball's site.

**Proof.** Along a succession of replacements the radii satisfy $u_{i+1}<u_i/2$. A common support agent bounds the distance between consecutive sites by $u_i+u_{i+1}$. The total displacement is at most

$$
u_0+2\sum_{i\ge1}2^{-i}u_0=3u_0.
$$

A zero-radius record cannot be replaced.

For the second claim, select $q$ agents of the given ball and look back to the last of their arrivals. At that time the proposed radius was $s\le R$, and the proposed site was within $R+s\le 2R$ of the given site via the arriving agent. Either the proposal was accepted or a record of radius $t\le 2s$ blocked it. In the latter case the blocker was within $s+t$ of the proposed site by overlap. In either case there was a record of radius at most $2R$ at distance at most $5R$. Following its successors adds at most $6R$, giving $5R+6R\le 12R$. $\square$

## 3. Epochs and the three layers

Let $b$ be the unique power of two with $b\le h<2b$. An **epoch** is a maximal interval with fixed $b$. A quota increase is by one, so at a boundary $b$ doubles. A vertex $v$ has location $z_v$, scale $s_v$ and a chosen support for counting agents. Its location need not be feasible. We describe the layers from highest to lowest.

### Layer C

Group all live records with $q\ge 4b$ by birth index. Each nonempty group of birth $j$ gives one vertex at $x_j$. Its scale $s$ is the least radius in the group. Choose the support of one minimizing member. Every agent in this support is within $2s$ of $x_j$, since the member's ball contains $j$. After the birth insertion no record ever joins that group within the epoch. Its scale can only increase until the group disappears.

### Layer B

Each live $2b$-record gives a vertex at its site $z$ with its radius $s$ and its support, subject to the following rule. Suppress the vertex if a C vertex at $x$ of scale $t$ satisfies

$$
t\le 8s,\qquad d(z,x)\le 20s.
$$

Store a minimum-radius member of that C group as evidence. The B vertex stays absent for the rest of the epoch even if the C group disappears. Its underlying record remains subject to the ordinary fixed-threshold update. If that record is deleted, its successor is tested separately.

### Layer A

Maintain pairwise disjoint **bases**, each consisting of at least $b$ agents in a ball of radius $s$ at a feasible site $z$. Each base owns a nonempty list of active demands. For every demand $(y,R)$ on its list we require

$$
s\le 2R,\qquad d(z,y)\le 20R. \tag{1}
$$

The base gives one A vertex at $z$ with scale $s$. For the vertex's counting support choose the support of any one demand on the list. A base can have fewer than $h$ agents, whereas the chosen demand always has at least $h$.

Suppress a listed demand $(y,R)$ if **any** live $2b$-record, including one with a suppressed B vertex, or any C vertex has scale at most $400R$ and location within $400R$ of $y$. For a record use its radius and site. Store that record as evidence, or a minimum-radius member in the C case. Remove the demand from its list for the rest of the epoch. Delete bases with empty lists. Stored evidence always identifies an underlying record at the time of suppression, so Lemma 2 applies even after its deletion.

### Building and updating the lists

**At an epoch boundary**, use $b$ for the *new* power of two. Keep the old B suppression decisions and evidence available during the transition. Rebuild C and test B suppression at the new thresholds. Discard the old A lists and reconsider every retained demand, including those previously suppressed or set aside.

For each such $(y,R)$ choose a live $b$-record of radius $s\le 2R$ at distance at most $12R$ from $y$, using Lemma 2 on the demand support. This record was a $2(b/2)$-record immediately before the boundary.

* If its old B vertex was suppressed, **set the demand aside** for this epoch. Keep the old record's site and radius and its B suppression evidence. No A vertex is created for this assignment.
* Otherwise, use the record as a base, grouping all demands assigned to it on one list. Each such base inherits a distinct old B vertex with unchanged site and scale. The base keeps a copy of the support, independent of future updates to the record family.

Apply A suppression and prune empty lists. The initial epoch begins empty. Within an epoch, a quota increase alone only expires demands and prunes lists. A base's own agents remain fixed even if the demand that first led to its creation expires.

**At an insertion**, first update all fixed-threshold families, form the resulting C groups and test every unsuppressed B record, old or new, for suppression. Then consider all new demands, which contain the arriving agent $j$. Use demand $(j,h)$ as the proposed base, writing $w,r$ for its site and radius.

* If any existing base overlaps the proposed base and has scale at most $2r$, assign all new demands to one such base.
* Otherwise, replace all overlapping bases by the proposed base. Transfer their lists to it and add every new demand. This also covers the case of no overlap.

Test A suppression on all listed demands, including previously active ones, and prune empty lists. No suppressed or set-aside demand returns to a list within the epoch. At the end of either stage choose counting supports from the resulting lists and groups.

**Lemma 3.** The bases remain disjoint, have size at least $b$ and satisfy (1) for every demand they own.

**Proof.** At the boundary these are disjoint $b$-records. A base created on insertion has size $h\ge b$ and replaces every base it intersects. For a new demand $(y,R)$ we have $r\le R$ by minimality and $d(w,y)\le r+R\le 2R$ via agent $j$. A blocking base has scale at most $2r$ and lies within $3r$ of $w$ by overlap. The initial distance is therefore at most $2R+3r\le 5R$ for a new demand. At a boundary the initial distance is at most $12R$ by Lemma 2. In both cases the initial scale is at most $2R$.

Follow that demand from its first assignment in the epoch. Each transfer replaces its base by one of less than half the previous scale, and the two sites are separated by at most the sum of the scales. The geometric sum in Lemma 2 bounds **all** transfers together by three times the initial scale, hence by $6R$. The distance stays at most $18R\le 20R$, and the scale never increases. $\square$

## 4. Coverage after suppression

**Lemma 4.** Suppose every current vertex $v$ has $d(z_v,P)\le 8s_v$. Then $d(y,P)\le 51600R$ for every retained demand $(y,R)$.

**Proof.** First consider an arbitrary live member of a C group, of radius $u$. Its site is within $u$ of the group's birth location, and the group scale is at most $u$. Thus the member's site is within $9u$ of $P$.

Now take a live $2b$-record of radius $s$ at $z$. If its B vertex is present we have distance at most $8s$. If suppressed, its stored C member had radius $t\le 8s$ and site within $20s+t$ of $z$. Its threshold is at least $4b$. A live successor at that threshold still belongs to some C group, possibly of another birth. By Lemma 2 and the preceding paragraph,

$$
d(z,P)\le 20s+t+3t+9t=20s+13t\le 124s.
$$

Consequently the site of every live record of radius $u$ at threshold $q\ge 2b$ is within $124u$ of $P$. For **any earlier record** at such a threshold, of radius $u$ and site $w$, follow its successors first. This yields

$$
d(w,P)\le 3u+124u=127u. \tag{2}
$$

In (2) the threshold is compared with the current $b$. The record itself may predate this epoch.

There are three possibilities for a retained demand.

**Active.** Its base and (1) give $d(y,P)\le 20R+8s\le 36R$.

**Suppressed in A.** Its evidence has threshold at least $2b$, radius $u\le 400R$ and site within $400R+u$ of $y$. The extra $u$ accounts for the distance from a C birth to its member's site. By (2),

$$
d(y,P)\le 400R+128u\le 51600R.
$$

**Set aside at the boundary.** Its selected old B record had radius $s\le 2R$ and site within $12R$ of $y$. That record itself has threshold only $b$ and might have disappeared. Its stored suppressing member, however, had threshold at least $4(b/2)=2b$, radius $t\le 8s$ and site within $20s+t$ of the old B site. Even if the successor is now a suppressed B record, (2) applies to the member and gives

$$
d(y,P)\le 12R+20s+128t\le (12+40+2048)R=2100R.
$$

These estimates use current open sites throughout, so no old site needs to remain open on account of a suppression. $\square$

## 5. Paths and the budget of sites

Use the order $A,B,C$. Draw every arc $u\to v$ from a lower to a higher layer satisfying $8s_u\le s_v$ and the appropriate distance bound

$$
d(z_u,z_v)\le
\begin{cases}
4s_v & A\to B,\\
3s_v & B\to C,\\
5s_v & A\to C.
\end{cases} \tag{3}
$$

This allows an old arc to survive a change in counting supports.

**Lemma 5.** Counting supports are pairwise disjoint within A and within B. Across layers every overlap gives an arc.

**Proof.** Suppose two A counting supports intersect. Write $(y,R)$ for the chosen demand of larger radius. The other demand site is within $2R$ of $y$. By (1) every agent in either **base** lies within $2R+20R+2R=24R$ of $y$. These bases are disjoint and together have at least $2b$ agents. Lemma 2 gives a live $2b$-record of radius at most $48R$ with site within $288R$ of $y$. This would suppress $(y,R)$, a contradiction. B disjointness follows from the fixed-threshold construction.

For a B and C overlap we have $d(z_B,z_C)\le s_B+2s_C$. If $s_C\le 8s_B$, this is at most $17s_B$ and B would be suppressed. Hence $s_C>8s_B$ and the distance is at most $3s_C$.

For an A overlap with a higher vertex $v$, let $(y,R)$ be the A counting demand. The common agent gives $d(y,z_v)\le R+2s_v$. If $s_v\le 100R$, this is at most $201R$ and A suppression applies. Therefore $s_v>100R\ge 8s_A$ and

$$
d(z_A,z_v)\le 21R+2s_v\le 4s_v.
$$

This proves (3) for both remaining types of overlap. $\square$

**Lemma 6.** Any vertex-disjoint directed path cover, with singletons allowed, can be reduced to a cover by at most $k$ paths whose starts are a subset of the original starts.

**Proof.** Make left and right copies of the vertex set $V$, with an edge from $u$ on the left to $v$ on the right for every arc $u\to v$. The consecutive pairs of the given paths form a matching. Conversely any matching determines paths because each vertex has at most one predecessor and one successor, and layer order excludes cycles. With matching $M$ the path count is $|V|-|M|$. Starts correspond to unmatched right copies.

Augment along alternating paths from unmatched left copies to unmatched right copies until no such path remains. Flip the matching status of every edge along each augmenting path. Each internal right copy exchanges one matched edge for another and the final right copy gains a matched edge. The matching grows by one and every previously matched right copy stays matched. Thus the starts can only decrease as a set.

From all unmatched left copies follow unmatched edges left to right and matched edges right to left. Let $L$ and $R$ be the sets of original vertex labels reached on the respective sides. Every reached right copy is matched, since otherwise we could augment. Its partner is reached on the left, and every reached matched left copy was reached from its partner. Thus

$$
|L|-|R|=|V|-|M|.
$$

Every neighbor of a reached left copy is reached on the right, including its matched partner if it has one. Hence $I=L\setminus R$ contains no arc and $|I|\ge |V|-|M|$.

Charge $h$ units per vertex of $I$ to agents in its counting support. For A or B charge one unit to each of $h$ distinct agents, possible since $2b>h$ and each listed demand has size at least $h$. By Lemma 5 and the absence of arcs, these charges are disjoint from one another and from all C charges in $I$. For a C vertex with chosen member of threshold $q$, charge $h/q$ to each of its $q$ agents. Each agent occurs at most once per threshold by disjointness of the records and uniqueness of their birth groups. Its total C charge is at most

$$
\sum_{\ell\ge0}\frac{h}{4b\cdot 2^\ell}=\frac{h}{2b}<1.
$$

Thus $h|I|\le n$, so the final path count is at most $\lfloor n/h\rfloor\le k$. This argument also applies when the new quota has just been imposed on the old population. $\square$

## 6. Updating paths without spending a second exchange

Assign a feasible site $p$ to each path. Paths may share a site. We maintain the bounds

$$
d(p,z_v)\le
\begin{cases}
8s_v & v\text{ in A or B},\\
7s_v & v\text{ in C}
\end{cases} \tag{4}
$$

at every vertex of its path. The tighter bound at C allows its location to move by one scale when it becomes a B at an epoch boundary.

It suffices to verify (4) at the start. Along any arc $u\to v$, a site serving $u$ satisfies

$$
d(p,z_v)\le 8s_u+5s_v\le 6s_v.
$$

In particular a C vertex with a predecessor satisfies the stronger bound $6s_v$. When applying Lemma 6, keep the site of each remaining start and use it along the resulting path. Only the starting vertices matter, so this operation needs no new site even if many successors change.

We next construct the cover to which Lemma 6 is applied after each stage. All assignments during construction are provisional. We open sites only after reducing the cover.

### Changes within the same epoch

On each old path keep the surviving vertices in their old order, discarding an empty path. Surviving A and B vertices have unchanged locations and scales. A surviving C vertex stays at the same location and can only grow in scale. Since C is terminal, all old arcs with surviving endpoints still satisfy the scale condition and (3).

The only possible deletion between two survivors is the loss of B from $A\to B\to C$, whether by suppression or deletion of the underlying record. The direct arc $A\to C$ is permitted. Indeed, writing the old scales as $s_A,s_B,s_C$, we have $64s_A\le s_C$ and

$$
d(z_A,z_C)\le 4s_B+3s_C\le \tfrac{7}{2} s_C\le 5s_C.
$$

Any growth of the C scale preserves these bounds. Retain the old site on each nonempty path. Every survivor already satisfied (4) for that site, including a C that becomes a start. This completes the construction for a quota increase within the epoch. For an insertion we will add the fresh vertices below.

### Doubling the epoch parameter

Throughout this transition $b$ is the **old** power of two, so the new one is $2b$. No agent arrives and no fixed-threshold record changes during this stage. Transform each path in order.

* Remove every old A vertex.
* An old B vertex becomes an A vertex with unchanged location and scale if its record supplies a nonempty new base list. Otherwise remove it. Every new A arises this way because demands assigned to suppressed old B records were set aside.
* For each old C group of birth $j$, the $4b$-record of that birth, if present and unsuppressed in the new epoch, gives a new B. The remaining records of thresholds at least $8b$ give a new C at $x_j$ if any remain. Substitute the resulting vertices in order, B before C. This allows both, either one or neither.

These substitutions account for each new vertex exactly once. We verify the new arcs and site assignments. Let $s$ be the old C scale. If the $4b$-record is present its radius equals $s$. At the common birth, the minimum radius for a support containing $j$ was nondecreasing in its size, since any larger support can be trimmed while retaining $j$. Surviving records keep their original radii. Thus whenever the new B appears, even in a tie, its site $w$ satisfies $d(w,x_j)\le s$ and its scale is $s$. The new C scale $t$, when defined, is at least $s$.

If both vertices appear, $t\le 8s$ would have suppressed the new B because $d(w,x_j)\le s$. Thus $t>8s$ and $d(w,x_j)\le 3t$, giving the required B-to-C arc. If an old B survives as A immediately before the substitution, its former arc into the old C had length at most $3s$ and its scale was at most $s/8$. With the new B present, the incoming arc now ends at $w$ and has length at most $3s+s=4s$. With only the new C present, the endpoint is unchanged and the length is at most $3s\le 5t$. In either case the scale condition holds.

Retain the same site $p$ on each nonempty transformed path. A starting A inherits the old B bound. A starting B obtained from C satisfies

$$
d(p,w)\le d(p,x_j)+d(x_j,w)\le 7s+s=8s.
$$

A starting C retains $d(p,x_j)\le 7s\le 7t$. These arguments apply even when earlier vertices of the old path disappear. Thus (4) survives arbitrarily many epoch changes, and the quota stage uses only old sites.

### Fresh vertices at an insertion

Return to writing $b$ for the current power of two. After retaining the old survivors there is at most one fresh vertex in each layer. A can create one base, B can receive one new $2b$-record, and all new higher records have the same birth $j$. Permanent suppression within the epoch prevents other vertices from reappearing.

**Lemma 7.** The fresh vertices that survive suppression form a single path in layer order if nonempty. A closest feasible site to $x_j$ serves this path.

**Proof.** A fresh A base and a fresh B record contain $j$, and a fresh C is located at $x_j$. If B and C both occur then $d(z_B,z_C)\le s_B$, so B suppression forces $s_C>8s_B$. This gives the arc from B to C.

Suppose a fresh A of scale $r$ survives. Choose any demand $(y,R)$ on its list, even if all new demands were suppressed and this one was transferred. By (1), $r\le 2R$ and $d(y,z_A)\le 20R$. For a fresh higher vertex $v$ we have $d(z_A,z_v)\le r+s_v$ via $x_j$. If $s_v\le 8r$, then

$$
s_v\le 16R,\qquad d(y,z_v)\le 20R+9r\le 38R.
$$

This would suppress the chosen demand. Hence $s_v>8r$ and $d(z_A,z_v)\le r+s_v\le 4s_v$, as needed for either possible arc.

Let $p$ be a closest feasible site to $x_j$. For fresh A or B, its own feasible site is within its scale of $x_j$, so $d(p,z_v)\le 2s_v$. For fresh C, the minimum-radius member supplies a feasible site within $s_C$ of $x_j$, giving $d(p,z_C)\le s_C$. These bounds imply (4). $\square$

### Opening the sites

The empty cover satisfies (4). After each quota change, transform the old paths as above and apply Lemma 6. Every required site is already open. At insertion, combine the paths of old survivors with the path from Lemma 7 if present, then apply Lemma 6 again. The final paths require at most $k$ distinct sites, all drawn from the old open set and the single candidate $p$.

If no new site is required, keep the open set unchanged. Otherwise at most $k-1$ old sites are required, so exchange any one unneeded old site for $p$. This keeps exactly $k$ sites open. By induction (4) holds after every stage. Lemma 4 now gives the demand bound, and Lemma 1 proves the theorem. All comparisons use the stated weak inequalities for blocking and suppression. No step divides by a radius, so zero scales and zero-radius demands are included.

## 7. Online choices and computation

Fix deterministic choices for all ties, including minimum balls, supports, list entries, witnesses, augmenting paths and spare sites. All choices use the fixed metric and the prefix seen so far. The argument holds after each insertion even if the next agent is chosen in response to the open sites.

For a finite explicit instance, at each feasible site sort the distances to the earlier agents. For size $m>1$ the radius needed there is the maximum of the distance to the arrival and the $(m-1)$-st earlier distance. For $m=1$ only the arrival distance matters. Minimizing over sites gives all required balls and supports in polynomial time. There are at most $n(n+1)/2$ demand representatives and only powers of two up to $n$ need records. Each insertion creates at most one record per such threshold. Keeping even the full successor history, testing suppressions and overlaps, and finding augmenting paths in the finite bipartite graph all take polynomial time and space.
