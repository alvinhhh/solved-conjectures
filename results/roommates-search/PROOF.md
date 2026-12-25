# Quadratic time is optimal for finding an $(n-1)$-stable roommates matching

Each of $2n$ agents ranks all the other agents in strict order. Write $r_a(b)$ for the position of $b$ in the list of $a$, starting at one. A perfect matching with partner map $\pi$ is **$t$-stable** if there is no pair $a,b$ with

$$
r_a(\pi(a))-r_a(b)\ge t
\quad\text{and}\quad
r_b(\pi(b))-r_b(a)\ge t.
$$

Such a pair would *block* the matching. Throughout the proof we take $t=n-1$.

**Theorem.** For every $n\ge4$, a deterministic algorithm finds an $(n-1)$-stable perfect matching in $O(n^2)$ time using $O(n^2)$ words on a word RAM with explicit preference lists. Each entry occupies one $\Theta(\log n)$-bit word. For all sufficiently large $n$, any algorithm that succeeds with probability at least $2/3$ on every input needs $\Omega(n^2)$ expected input probes in the worst case, even with unit-cost access to both lists and inverse lists. In particular the optimal deterministic worst-case time is $\Theta(n^2)$.

[Peter Hegarty, *On t-stable matchings for roommates. Part I: Existence and algorithmic complexity*, Theorem 1.4](https://arxiv.org/pdf/2612.27472v1#page=3) gives the sharp universal threshold $n-1$ for $n\ge4$. At the [end of §4, p. 28](https://arxiv.org/pdf/2612.27472v1#page=28), Hegarty gives a naive running time of $O(n^5)$ for finding such a matching and writes “We leave it as an open problem what is optimally achievable.” This resolves the unnumbered search question in the model of the theorem above. Question 4.9 on the same page concerns deciding existence at the smaller threshold $n-d$ for fixed $d\ge2$.

The algorithm adapts the exchanges in [Hegarty, §3, pp. 6–19](https://arxiv.org/pdf/2612.27472v1#page=6). A single pass over a greedy matching removes all augmenting paths of length three. A shortest-path search finds an exchange or certifies the structure of the remaining graph. When the exchanges involve three choices, precomputed ranks reduce the third choice to at most two candidates. The resulting algorithm never needs to compute a maximum matching.

## 1. Lower bounds

One probe reads one entry, either the name at a list position or the rank of a name. We allow arbitrary computation between probes. The algorithm must output the actual pairs. If an algorithm writes to the input, it can record the written values privately and answer subsequent reads of those locations without probing the input.

### 1.1. A direct deterministic adversary

For $n\ge8$, a deterministic algorithm that always succeeds requires at least $n^2/32$ probes in the worst case. Label the agents cyclically modulo $2n$. The next $n-1$ agents clockwise from an agent form its forward set. No two agents are forward from each other.

Let $h=\lfloor n/8\rfloor$. Maintain a partial permutation in each row. Through the first $h$ probes of that row, answer a fresh request for the rank of a name by a fresh rank at least $n+h$, and a fresh request for the name at a position by a fresh member of the forward set. Give consistent answers for entries already determined. The two pools have sizes $n-h$ and $n-1$, both larger than $h$. When a row exceeds the cap, complete the permutation arbitrarily and answer consistently thereafter.

Suppose the algorithm stops after fewer than $n^2/32$ probes with a perfect matching. Fewer than $n/4$ rows exceed the cap, since $h+1>n/8$. In each matched pair at least one agent has a nonforward partner. Consequently more than $3n/4$ agents have nonforward partners and are within the cap. Among these $k>3n/4$ agents at most

$$
kh+k/2<\binom{k}{2}
$$

unordered pairs are excluded by a name assigned in either direction or by a matching edge. The inequality uses $k>2h+2$. Choose a remaining pair. In each of the two rows the partner either already has rank at least $n+h$ or can be placed there. Indeed a fresh request for a name could only have returned a forward partner. Place the other selected agent at an unassigned rank among the first $h+1$ and complete both permutations, then complete the remaining rows. Both gains are at least $(n+h)-(h+1)=n-1$. The answers to all probes are unchanged, so determinism gives the same output on this completed input, a contradiction.

### 1.2. Randomized search

Set $c=\lfloor n/8\rfloor$ and put aside a group $S$ of $2c+1$ agents. Place the $m=2n-2c-1$ remaining agents around a circle. On the base input each circular agent lists the next $(m-1)/2=n-c-1$ clockwise successors in order, then $S$, then all the remaining circular agents. Call those in the last group *backward* for that agent. The unspecified orders and the lists of $S$ are arbitrary and fixed.

Fix any perfect matching. Let $k$ count the circular agents with backward partners. Each pair internal to the circle contributes exactly one, since $m$ is odd. At most $|S|$ circular agents have partners in $S$, so

$$
k\ge (m-|S|)/2=n-2c-1\ge n/2.
$$

Call the $k$ agents *disadvantaged*. Their partner ranks are at least $n+c+1$. Draw an arc $i\to j$ from each circular agent to each of its next $c$ clockwise successors, giving $mc$ arcs. At least a $1/64$ fraction have both ends disadvantaged. To see this, partition the circle consecutively into at most 16 intervals of length at most $c+1$, possible since $16(c+1)>2n$. Each pair in one interval gives such an arc. If the interval counts of disadvantaged agents are $k_\ell$, Cauchy–Schwarz gives, for sufficiently large $n$,

$$
\sum_\ell\binom{k_\ell}{2}
\ge \frac{k^2/16-k}{2}
\ge \frac{n^2}{256},
\qquad mc\le \frac{n^2}{4}.
$$

Sample $K=256$ independent uniform arcs. If any two share an endpoint, keep the base input. Otherwise, for each sampled $i\to j$, transpose the name $i$ in row $j$ with the entry at an independently uniform position among the first $c$. Update inverse lists as well.

The probability of any collision is at most $4\binom K2/m$, since each of the four possible endpoint equalities for two independent draws has probability $1/m$. Without collisions, any sampled arc between disadvantaged agents becomes a blocking pair. Row $i$ is unchanged and already ranks $j$ among the first $c$. The partner of $j$ was backward and distinct from $i$, since $j$ is forward for $i$ and $i$ has a backward partner. Thus neither partner rank changes, and both gains are at least $n+1$. By independence of the sampled arcs, any fixed output succeeds on this random input with probability at most

$$
(63/64)^K+4\binom K2/m < 1/10
$$

for all sufficiently large $n$. This also holds for an invalid output, which never succeeds.

Each particular word of either table changes with probability at most $K/(mc)$. For one draw the receiving row is uniform on the circle. Conditional on that row, the two transposed names are uniform on disjoint sets of size $c$, namely the $c$ preceding circular agents and the first $c$ names of the row. Their old positions are likewise uniform on two disjoint sets of size $c$. Discarding collisions can only reduce the probability of a change.

Fix the algorithm's coins, independent of the input perturbation, and consider its sequence of $q$ probes on the base input. Until it reads a changed word it follows the same sequence on the perturbed input. The probability of such a read is at most $qK/(mc)$ by a union bound. Without a changed read the output is the fixed base output. Averaging over the coins and using the success guarantee on each input gives

$$
2/3\le 1/10+K\,\mathbb E[q]/(mc).
$$

Since $mc=\Theta(n^2)$, the expected probe count on the base input alone is $\Omega(n^2)$.

## 2. A matching with no short augmenting path

Call an agent *happy* if its partner ranks among its first $n-1$ names. Happy agents cannot block. Build the graph $H$ with edge $ab$ whenever $r_a(b)<n$ and $r_b(a)<n$. Let $L(a)$ and $T(a)$ denote the last and the $n$-th name in row $a$. Say that $a$ *desires* $b$ if switching to $b$ would improve its rank by at least $n-1$.

A block outside $H$ must have an end $a$ paired with $L(a)$ and the other end equal to $T(a)$. Indeed if $r_a(b)\ge n$, a gain of at least $n-1$ requires $r_a(b)=n$ and current rank $2n-1$. This is the observation of [Hegarty, Lemma 3.1](https://arxiv.org/pdf/2612.27472v1#page=7).

Build both preference tables and the adjacency matrix of $H$. Greedily take a maximal matching of $H$. Visit each original matched edge $ab$ once. If distinct currently exposed vertices $u,v$ satisfy $ua,bv\in H$, replace $ab$ by these two edges. A scan for the first two exposed neighbors at each end suffices to decide this in $O(n)$ time.

The exposed set only shrinks, so no surviving original edge can be the middle of an augmenting path of length three. Each new edge has one end in the original independent exposed set, and that end has no currently exposed neighbor. Thus no augmenting path of length one or three remains. Write $M$ for the resulting matching, $W$ for its covered vertices and $U$ for its exposed vertices. If we replace a matched edge by an $H$-edge to an exposed vertex, the new exposed set is independent. Otherwise the newly exposed mate and another exposed vertex would witness a length-three augmentation before the exchange.

## 3. Completing the exposed set

The following test works for any $H$-matching whose exposed set $U$ is independent. All covered vertices are happy. Thus a block must lie in $U$ and involve an agent paired with its last choice. If $|U|=0$ or $2$, every completion works.

### 3.1. Avoiding last choices

Let $m=|U|\ge4$. Forbid the unordered pairs $aL(a)$ internal to $U$. There are at most $m$ such pairs. Call $x$ a *star center* if every pair joining $x$ to another member of $U$ is forbidden. Assume first that there is no star center.

For $m\ge6$, greedily take a maximal matching of allowed pairs. Four exposed vertices would induce six forbidden pairs with at most four owners, which is impossible. By parity, zero or two vertices remain. If two remain, say $a,b$, first try to augment through one matched edge. On failure at least two of the four possible links from each matched edge to $a,b$ are forbidden. Counting $ab$ as well leaves at most one forbidden pair internal to the covered vertices.

Each of $a,b$ has an allowed neighbor and they can choose neighbors on different matched edges. Otherwise both neighbor sets are confined to the same edge, and to the same singleton since no augmentation was possible. That would require $2m-5>m$ forbidden pairs. Scan pairs of matched edges to choose these neighbors. Write the chosen edges as $AA',BB'$ with $aA,bB$ allowed. Replace them by $aA,bB,A'B'$ if the displaced mates can be paired.

If $A'B'$ is forbidden, both $bA',aB'$ must be forbidden since no one-edge augmentation worked. At least one of $aA',bB'$ is allowed, since otherwise $a,b,A',B'$ induce a forbidden four-clique. Switch that choice on its own matched edge. The new displaced pair is allowed because $A'B'$ was the only internal forbidden pair.

For $m=4$, try the three completions. If all three use a forbidden edge, choosing one such edge from each gives three pairwise intersecting edges. In the absence of a star center these form a triangle with cyclic ownership. Label its vertices $a,b,c$ so $L(a)=b,L(b)=c,L(c)=a$, and let $s$ be the fourth vertex. Rotate the labels so $L(s)\notin\{a,b\}$. When $s$ takes $a$, only $b$ has its last choice, and it can only block with $s$ since $a$ ranks $b$ last. Likewise when $s$ takes $b$, only $c$ can block and only with $s$. Failure twice requires

$$
r_s(a)\ge r_s(b)+n-1\ge r_s(c)+2n-2,
$$

contradicting $L(s)\ne a$.

### 3.2. A common last choice

We derive for every even $m\ge4$ the structure used for $m\ge6$ in [Hegarty, Lemmas 3.18 and 3.19](https://arxiv.org/pdf/2612.27472v1#page=16). Take a star center $x$ and put $O=U\setminus\{x\}$. The only possible exception to $L(u)=x$ throughout $O$ is $y=L(x)$ if $y\in O$. If there is such an exception, pair $xy$ and finish arbitrarily. Only $x$ takes its last choice and all other potential blockers rank $x$ last.

Thus every $u\in O$ ranks $x$ last. Try $xu$ for each $u\in O$. Only $u$ can cause a block, since no other member of $O$ desires $x$. If $T(u)\notin O$, finish arbitrarily. Otherwise put $v=T(u)$ and try to give $v$ any partner $z\in O\setminus\{u,v\}$ with $r_v(z)\le r_v(u)+n-2$. One scan per $u$ suffices. A successful choice permits arbitrary completion.

If all tests fail then $T$ maps $O$ into itself, and $v=T(u)$ ranks $u$ ahead of every other name of $O$ in its list. Thus $T$ is injective on $O$, since two distinct preimages would both have to be the unique highest-ranked name of $O$ for $v$. Consequently $T$ permutes $O$. It has no two-cycle, since $r_v(u)=n$ would permit any such $z$ as $L(v)=x$. In particular $z=T(v)$ is an available test name of rank $n$, so failure forces $r_v(u)=1$. Writing $f=T^{-1}$ on $O$, every $v\in O$ therefore ranks $f(v)$ first, then $n-2$ members of $W$, then $T(v)$, with $x$ last. In particular $|W|\ge n-2$, because positions $2$ through $n-1$ in any of these rows belong to $W$.

### 3.3. One more internal test

If an $H$-edge joins $U$ to $W$, use it to replace its incident matched edge and repeat the internal test once. Section 2 guarantees independence of the new exposed set. A second failure is impossible. If $x$ left $U$, all the old members of $O$ still rank the absent $x$ last. If $u\in O$ left, at least two old members of $O$ remain and both rank $x$ last, forcing $x$ to stay the center. But $f(u)$ still has $T(f(u))=u$, now outside the exposed set. Both cases contradict the structure required for failure.

On reaching the next step all vertices of $U$ are therefore isolated in $H$. The tests so far cost $O(n^2)$ in total.

## 4. Releasing two covered agents

If some $a\in W$ ranks $x$ in its first $n-1$, let $b$ be its mate. Replace $ab$ by $xa,bq$ where $q$ is any member of $O$ other than $L(b)$, then finish inside $O$. All of $W$ except possibly $b$ are happy, and only $x$ could have its last choice. The only possible block is $xb$. If it occurs, $b$ ranks $x$ in its first $n-1$ since it avoided its last choice. Also $xb\notin H$, so $a=L(x)$ and $b=T(x)$. Interchanging $a,b$ and choosing $q$ afresh works. Now $b$ is happy, $x$ is with $T(x)$ and nobody has a last choice. Henceforth assume $r_w(x)\ge n$ for all $w\in W$.

### 4.1. Finding a pair to release

Call distinct $a,b\in W$ *available together* if $W\setminus\{a,b\}$ has a perfect $H$-matching. We find an available nonedge or certify the component structure used by [Hegarty, Theorem 3.6](https://arxiv.org/pdf/2612.27472v1#page=10). Write $\mu$ for the mate involution on $W$.

First scan the nonmatching edges $uv$ of $H[W]$. If $\mu(u)\mu(v)$ is a nonedge, inserting $uv$ in place of the two incident matching edges releases this nonedge.

Otherwise $\mu$ is an automorphism of $H[W]$, since it also preserves the matching edges and is its own inverse. Form the reflexive symmetric relation $u\sim v$ given by $u\mu(v)\in H$. The map $\mu$ preserves this relation, and mates are never related. Search each connected component of the relation for unrelated nonmates. If found, take a shortest path between them. Some consecutive triple $u,v,w$ has nonmate endpoints, automatically unrelated by shortestness. Indeed for a two-edge path this holds by choice. If the first two triples on a longer path both had mate endpoints, the first four vertices would be $u,v,\mu(u),\mu(v)$, admitting the shortcut $u\sim\mu(v)$ by applying $\mu$ to $v\sim\mu(u)$. The three vertices of the chosen triple lie on distinct matching edges. Replace these edges by $u\mu(v),v\mu(w)$. This releases $\mu(u),w$, a nonedge because $u\not\sim w$.

Otherwise within each component every two distinct nonmates are related. Because $uv\in H$ exactly when $u\sim\mu(v)$, a component invariant under $\mu$ gives a complete even component of $H$. Two components interchanged by $\mu$ give a complete balanced bipartite component. There are no other edges. In either type of component the endpoints of any $H$-edge can be released by pairing the remaining vertices within that component.

This costs $O(n^2)$ using component labels, a matrix scan and at most one breadth-first search for the path.

### 4.2. Testing one exchange

For an ordered available pair $a,b$, use $xa,bq$, where $q\in O$ avoids $L(b)$, and retain an $H$-matching of the rest of $W$. If $L(a)=x$ and $\xi=T(a)\in O$ and $q\ne\xi$, protect $\xi$ by pairing it to either $f(\xi)$ or $T(\xi)$, choosing one other than $q$. The names are distinct because $T$ has no two-cycle. In the first case $\xi$ is happy. In the second it desires only $f(\xi)$, who would need the last choice $x$ to reciprocate, since $T(f(\xi))=\xi$. Finish inside $O$ arbitrarily.

The only possible blocks are $ab$, and $aq$ when $L(a)=x$ and $q=T(a)$. Indeed $H$-blocks can only involve $a,b$. Only $x,a$ can take their last choice. Nobody outside their pair can gain enough by moving to $x$, since the other agents avoid their last choices and rank $x$ at least $n$. The protection argument disposes of any vulnerable $\xi$ distinct from $q$.

For an available nonedge, orient it so $r_b(a)\ge n$. Then $b$ cannot desire $a$, so any $q$ also avoiding $T(a)$ works. We can thus assume the special component structure. For each ordered $H$-edge $ab$, test the best $q$ in $b$'s order among $O\setminus\{L(b),T(a)\}$, and also $q=T(a)$ if admissible. The first test suffices for the whole ordinary range, since the one possible block there is monotone in $r_b(q)$. There are at least three members of $O$. Precompute each row's first three $O$-names so that selecting and testing the two candidates takes constant time per edge.

For distinct $w,v$ define the set of partners with which $w$ would have insufficient gain by switching to $v$,

$$
D_w(v)=\{z\ne w\mid r_w(z)\le r_w(v)+n-2\}.
$$

Suppose all preceding tests fail. For every ordered edge $ab$ of $H$,

$$
x\notin D_a(b),\qquad D_b(a)\cap O\subseteq\{T(a)\}.
$$

The first assertion follows from failure for ordinary $q$. For the second, $L(b)$ lies outside $D_b(a)$ and any ordinary $q$ inside would work. If $z\in D_b(a)\cap O$, failure for $q=z$ requires $L(a)=x$, $T(a)=z$ and

$$
r_z(b)\ge r_z(a)+n-1,\qquad r_z(a)<n<r_z(b).
$$

The strict inequalities hold because the first, $n$-th and last names in row $z$ all belong to $U$.

## 5. Exchanges between components

We combine the counts for $|U|=4$ and $|U|\ge6$ given by [Hegarty on pp. 14–15](https://arxiv.org/pdf/2612.27472v1#page=14) and [p. 19](https://arxiv.org/pdf/2612.27472v1#page=19). For $w\in W$ let $\lambda w$ be its lowest-ranked $H$-neighbor, $C_w$ its component in $H[W]$, and $D_w=D_w(\lambda w)$. Put $\eta_w=|D_w\cap O|\le1$. If $w$ has degree at least two then $\eta_w=0$. To prove this, suppose $z\in D_w\cap O$. The neighbor $v=\lambda w$ of $w$ would have $T(v)=z$ and $r_z(v)<n$ by Section 4.2. The component of $w$ is regular because it is complete or complete balanced bipartite. Thus $v$ also has degree at least two, so $r_v(\lambda v)\ge2$. Hence $D_v$ includes the $n$-th name $z$ of $v$, forcing $r_z(v)>n$ by the same inequalities with $b=v$.

### 5.1. Testing a pair

Try each ordered pair $p,P$ from different components with $P\in D_p$ and $p\in D_P$. Set $a=\lambda p$, $c=\lambda P$. Match

$$
xa,\qquad cq,\qquad pP
$$

for $q\in O$ avoiding $L(c),T(a)$. Protect $T(a)$ as before if needed. Complete the remaining $W$ by $H$-edges and finish inside $O$. This is possible because $ap$ and $cP$ can be released in their separate components.

The only potential $H$-blocks among $a,c,p,P$ are $ap,cP$, ruled out by the two conditions on $D_p,D_P$. Also $p,P$ avoid their last choices, since each gives the other rank at most $2n-3$. As before $x$ cannot block. The only possible block requires $L(a)=x$ and $T(a)\in\{c,P\}$ desiring $a$. In particular $T(a)\ne p$ because $ap\in H$. Test the best permitted $q$ for $c$, which minimizes its desire to switch, again in constant time.

Call an eligible unordered pair *bad* if both orders fail. For such a pair $L(a)=L(c)=x$, $T(a)\in\{c,P\}$ and $T(c)\in\{a,p\}$. We cannot have both $T(a)=c$ and $T(c)=a$, since $c$ avoids its last choice in the first order and could then gain at most $n-2$ by switching to $a$. Thus, up to reversal, $T(a)=P$ and

$$
r_P(a)\le r_P(p)-(n-1)<r_P(c).
$$

The second inequality uses $p\in D_P$. Charge this bad pair to $p$. The charged vertex uniquely determines $P=T(\lambda p)$, so the charge is injective.

### 5.2. Counting eligible pairs

Write $|U|=2s$ and define

$$
B=\{w\in W\mid L(\lambda w)=x,\ T(\lambda w)\in W\},
\qquad E_w=r_w(\lambda w)-\deg_H(w)\ge0.
$$

Both ends of every bad pair belong to $B$. Each $w\in B$ has $\eta_w=0$ by Section 4.2. When a bad pair is charged to $p$, its other end $P$ has $E_P\ge1$ since $a$ belongs to another component and outranks $c=\lambda P$ in row $P$.

Let $J$ count the eligible unordered pairs. Count the directed incidences from $w$ into $D_w\setminus C_w$ with targets in $W$, and subtract the total number of unordered pairs in different components. A pair with both directions contributes one and every other pair contributes at most zero. Since $|D_w|=r_w(\lambda w)+n-2$, at most $|C_w|-1$ of its members lie in $C_w$, and $x\notin D_w$, we obtain

$$
\begin{aligned}
J&\ge \sum_{w\in W}\left(r_w(\lambda w)+n-2-(|C_w|-1)-\eta_w-\frac{|W|-|C_w|}{2}\right)\\
&=\sum_{w\in W}\left(s-1-\eta_w+E_w+\deg_H(w)-\frac{|C_w|}{2}\right).
\end{aligned}
$$

Every summand is nonnegative because $s\ge2$, $\eta_w\le1$ and each component has minimum degree at least half its size. If a bad pair exists then the sum over $B$ alone is at least $|B|+1$, more than the number of bad pairs. If none exists we succeed as soon as $J>0$. Thus failure requires $s=2$ and every $\eta_w=1$, since $|W|\ge n-2>0$ by Section 3.2. In this case the degree observation at the start of Section 5 shows that $H[W]$ consists of disjoint edges.

## 6. Three agents besides the center

We now have $|O|=3$. The last exchange follows [Hegarty, Lemmas 3.12–3.14](https://arxiv.org/pdf/2612.27472v1#page=12). Write $w'$ for the unique mate of $w\in W$ and $z_w$ for the single name in $D_w\cap O$. Let $A_z$ be the $n-2$ members of $W$ ranked above position $n$ by $z\in O$. Applying Section 4.2 with $a=w'$ and $b=w$ gives $z_w=T(w')$, $L(w')=x$ and

$$
w'\in A_{z_w},\qquad w\notin A_{z_w},\qquad z_w\ne z_{w'}.
$$

Each $w$ ranks at most one member of $O$ above position $n$ because $D_w$ contains all the first $n-1$ names. Hence at least $n-3$ nonmates of $W$ occur there. Each nonmate pair contributes at most one such incidence, and the number of nonmate pairs is

$$
\binom{2n-4}{2}-(n-2)=|W|(n-3).
$$

Equality forces every $w$ to rank $z_w$ above position $n$, and exactly one direction of every nonmate pair is above position $n$.

Seek distinct $\alpha,\gamma\in W$ with $r=z_\gamma$, $\alpha\in A_{f(r)}$, and either $\gamma=\alpha'$ or $r_{\alpha'}(\gamma')<n$. Take

$$
xT(r),\qquad f(r)\alpha,\qquad r\gamma,
$$

joining $\alpha',\gamma'$ when $\alpha,\gamma$ are nonmates, and retaining all untouched edges. The agents $f(r),\gamma$ and, when present, $\alpha'$ in the extra pair are happy. Thus no $H$-edge can block. Everyone except $x$ ranks $x$ last, so only $T(r)$ could cause a block, but its $n$-th name is the happy $f(r)$.

To see that the search succeeds, suppose the mate option always fails. With $A(w)=\{z\in O\mid w\in A_z\}$, put $u=z_w,v=z_{w'}$. Then $A(w)$ contains $v$ and excludes $u,f(v)$, while $A(w')$ contains $u$ and excludes $v,f(u)$. Exactly one of $f(v)=u,f(u)=v$ holds in a three-cycle. Thus the two sizes sum to at most three. The total is $3(n-2)$ over $n-2$ pairs, so each pair reaches equality and both sets contain every nonexcluded element. In particular $f(z_w)\in A(w)$ for every $w$. Since $|W|=2n-4>3$, two vertices have the same $z$ and cannot be mates. Order them to meet the rank condition on their mates. This search takes $O(n^2)$.

## 7. Running time

The initial matching, the two internal tests and the exchange search each use a constant number of matrix scans or at most $O(n)$ scans of length $O(n)$. Component labels, the first three $O$-names in each covered row, and the lowest-ranked $H$-neighbors all take $O(n^2)$ time to compute. The remaining loops test $O(n^2)$ candidates with constant work per candidate. Only a successful candidate needs its full matching constructed. These operations use $O(n^2)$ words and $O(n^2)$ time, as claimed.
