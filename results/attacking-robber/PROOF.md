# Two cops for each ordinary cop, without triangles

**Theorem.** For every positive integer $k$ there is a finite connected simple graph $G$ with no triangle and with

$$
c(G)=k,\qquad cc(G)=2k.
$$

This answers [Brendle, Lacaze-Masmonteil and Ueckerdt, Question 7.1](https://arxiv.org/pdf/2612.35905v1#page=29). It also gives the sharp bound for girth at least four in [Brendle's Question 6.1](https://algo.iti.kit.edu/_media/teaching/theses/ba-brendle-25.pdf#page=61). The case of arbitrarily large girth is separate. Our graphs for $k\ge2$ have four-cycles.

Cops choose their starting vertices, then the robber chooses his. The cops move first. On a turn, each moving player can stay or traverse an edge. Capture occurs if a cop is on the robber after a cop turn. In the attacking game the robber can remove one cop by moving onto that cop's vertex. He cannot attack during placement. We write $c$ and $cc$ for the minimum winning team sizes in the ordinary and attacking games, respectively.

We use the bound $cc\le 2c$ of [Bonato et al.](https://arxiv.org/abs/1308.2843). Double every cop in a winning ordinary strategy, keeping each pair together. The first attack leaves a cop on the robber, who can capture by staying put. Thus it suffices to win with $k$ ordinary cops and to evade any team of fewer than $2k$ cops in the attacking game. For $k=1$ use the four-vertex path as in the question's source. An ordinary cop wins from an internal vertex. Against one cop the robber can start outside the cop's closed neighborhood and stay until he can attack. We take a tree to have infinite girth.

Fix $k\ge2$. The construction gives a point $v$ exactly $k$ incident lines. An ordinary cop can direct the robber out of $v$ by approaching one of those lines. In the attacking game a lone cop on the line is vulnerable. The key is to let the robber test the protection of each line **separately**, using $4k$ ways out for each test.

## 1. Points, lines and branches

Write $[m]=\{0,\ldots,m-1\}$. A point is a triple $(\sigma,t,u)$ consisting of a sign, a binary string $t$ indexed by $[k]\times[4k]$ and a vector $u\in[2k]^k$. A jump $J_{is}$ reverses the sign, flips just bit $(i,s)$ and preserves the vector. Each jump is an involution.

A line label is a pair $(a,i)$ of a point and a colour $i\in[k]$. Its sign is that of $a$. To find the line $C_i(v)$ through $v$, set coordinate $i$ of its vector to zero and use this modified point with colour $i$. Thus each line used by a point contains $2k$ points. Two distinct points share at most one line. We keep the other labels as lines with no incident points.

A **branch** of colour $i$ goes from $v$ to $w=J_{is}v$ for some $s$. Call two lines **directly joined** when they have the same colour $i$ and their point labels are related by a colour-$i$ jump. This is a symmetric relation joining opposite signs. For a branch of colour $i$,

* $C_i(v)$ and $C_i(w)$ are directly joined.
* For every $j\ne i$, $C_j(v)$ and $C_j(w)$ have opposite signs but are not directly joined, since the flipped bit has first index $i$.

## 2. The graph

Include the points, the line labels and a hub $S$. Join points to their incident lines and include the direct edges between lines. Add the following vertices with the indicated edges. An ordered pair and its reverse specify different intermediate vertices whenever both are allowed.

| Vertex | Index | Edges to |
| --- | --- | --- |
| $X(v,i,w)$ | a branch from $v$ to $w$ of colour $i$ | $v,w$ |
| $Z(L)$ | any line $L$ | $S,L$ |
| $R(L,M)$ | opposite signs, no direct edge | $L,M$ |
| $G(L)$ | any line $L$ | $S$, and, if $L$ is negative, every line directly joined to $L$ |
| $Y(L,M)$ | $L$ negative and no direct edge from $L$ to $M$ | $G(L),M$ |

There are no further edges. In particular $v$ and $w$ on a branch are not adjacent.

Every line reaches $S$ via its $Z$ vertex. Every point reaches a line and all other vertices reach the hub, so the graph is connected. A triangle through $X,Z,R$ or $Y$ would require an edge between its two neighbors, excluded in every case. The neighbors of $S$ are independent. The remaining possible neighbors of a $G$ vertex are positive lines, also independent. The lines through a point all have one sign and direct edges switch signs, ruling out the remaining triangles. The two orientations of a branch already give a four-cycle.

## 3. Winning with $k$ ordinary cops

Say a vertex is covered if a cop is on or adjacent to it. If the robber ends a move there he loses on the next turn. The positions described below are at the **start of a robber turn**.

### Points and branches

At a branch vertex $X$ with endpoints $v,w$, two distinct cops covering $v,w$ win. The only possible escape from immediate capture is to stay, whereupon the first cop steps onto $v$ and the second maintains coverage of $w$. All options are now covered.

At a point $v$, suppose the cops can be numbered so that cop $i$ covers $C_i(v)$ for every $i$. Call a cop *on* if it occupies its assigned line. We show that every escape along a branch either loses or restores this position at a new point with strictly more cops on.

A move to a line loses. If the robber stays, the cops occupy their assigned lines. A second stay loses. Consider a move to either orientation of an $X$ with endpoints $v,w$ and colour $i$.

* If cop $i$ is on, it crosses the direct edge to $C_i(w)$. Another cop occupies its own line through $v$. Both endpoints are covered.
* Otherwise cop $i$ moves onto $C_i(v)$. Each other on cop $j$ moves to $R(C_j(v),C_j(w))$, and each other off cop occupies its assigned line through $v$. Returning to $v$ loses. If the robber stays on $X$, any cop on an $R$ can go on to the far line while cop $i$ stays. If there is no such cop, cop $i$ crosses to $C_i(w)$ and a different cop stays on its line. Either way the branch position is won.
* The remaining move is to $w$. Cop $i$ crosses to $C_i(w)$, the cops on $R$ vertices reach their far lines, and all others go from their lines to the corresponding $R$ vertices. They cover every assigned line through $w$. All previously on cops are on again, and cop $i$ has joined them.

There can be at most $k$ increases. This proves the point strategy.

### Lines

First consider a negative line $L$ with cop $A$ on a directly joined line, cop $B$ at $G(L)$ and all other cops at $S$. Staying loses. A move to a directly joined line loses to $B$. No $G$ vertex is adjacent to a negative line. In each remaining case $A$ steps onto $L$.

* At $Z(L)$ the other endpoint $S$ is covered by moving $B$ there.
* At $v$ on $L=C_i(v)$ choose $j\ne i$. Move $B$ to $Y(L,C_j(v))$ and the remaining cops to the $Z$ vertices for all other unassigned colours. This gives the point strategy.
* At an $R$ between $L$ and $M$, move $B$ to $Y(L,M)$. This covers $M$.
* At a $Y$ with other endpoint $G(L_0)$, move $B$ to $S$ to cover that endpoint.

For each intermediate vertex in this list, $A$ covers both the intermediate vertex and $L$, so the robber has no escape.

Now suppose the robber is on any line $L$, cop $A$ covers $L$, and the rest are at $S$. Staying or moving to a neighbor of $S$ loses. Again $A$ can step onto $L$. A move to a point is met by assigning the other cops to the corresponding $Z$ vertices. After a move to an $R$ with other endpoint $M$, send a second cop to $Z(M)$. After a move to a $Y$ send a second cop to its $G$ endpoint. All these cases are won.

If the robber goes directly to a positive line, keep the remaining cops at $S$. The same situation recurs, now with a positive line. A direct move to a negative line $M$ is met by sending a second cop to $G(M)$, the first line position above. Since signs alternate, at most two direct moves are needed to reach that position.

### Opening from the hub

Start all cops at $S$. The hub, $Z$ and $G$ vertices are covered. At a point occupy the corresponding $Z$ vertices. At a line send one cop to its $Z$. At an $R$ send two cops to the $Z$ vertices of its endpoints. The robber must stay, and one of the cops then steps onto a line to cover the $R$ as well. At $Y(L,M)$ send one cop to $G(L)$. Only a move to $M$ avoids immediate capture, and the same cop follows to $Y(L,M)$ to set up the line strategy.

It remains to start against the robber at $X$ on a colour-$i$ branch $vw$. Send cop $i$ to $Z(C_i(v))$. If the robber goes to $v$, send the others to their $Z$ vertices for $v$. If he goes to $w$, cop $i$ steps onto $C_i(v)$ to cover $C_i(w)$ and the others take their $Z$ vertices for $w$.

If he stays, cop $i$ steps onto $C_i(v)$ and now covers $v$. A move to $w$ is still met as above. On another stay send one cop $j\ne i$ to $Z(C_j(w))$. A move to $w$ still gives the point strategy by sending the remaining cops to their $Z$ vertices. A further stay lets cop $j$ step onto $C_j(w)$ and the branch strategy wins. Thus $c(G)\le k$.

## 4. How many escape routes can one cop block?

Write $N[x]$ for the closed neighborhood of $x$. Say a cop *threatens* $w$ when it is at distance at most two from $w$.

For a point $v$ and a colour $i$ fix the line $L_i=C_i(v)$ and the target set

$$
T_i(v)=\{J_{is}v:s\in[4k]\}.
$$

It consists of $4k$ distinct points. Each line contains at most one of them, since their strings are distinct.

**Two-string bound.** If $t'\ne t$, at most two strings obtained by flipping one bit of $t$ are within Hamming distance one of $t'$. Indeed, if $t,t'$ differ in one position, only that flip works. If they differ in two positions either of those two flips works. If they differ in more positions none works.

**Threat bound.** Every vertex other than $v,L_i,G(L_i)$ threatens at most two targets in $T_i(v)$.

To see this, a final step to a target $w$ must come from a branch vertex incident with $w$ or a line through $w$, unless the step is a stay. Consider the possible starting vertices within distance two.

* A point is $w$, shares a line with it or is joined to it by a branch. In each case its string differs from the target string in at most one bit. If its string is that of $v$, the only possibility is a branch flipping precisely $(i,s)$ back, giving the point $v$ itself. For other strings apply the two-string bound.
* A line contains $w$ or is directly joined to a line containing $w$. Again its string differs from the target string in at most one bit. If its string equals the string of $v$, a direct edge must reverse the very same flip. Its colour must therefore be $i$ and its label is obtained by reversing this jump on $C_i(w)$, giving $L_i$. The same argument applies to $G(L)$, since a two-step path from there to $w$ must use a direct neighbor of $L$.
* An $X$ can threaten only its two endpoints. A $Z$ or $Y$ can threaten only points on its line endpoint. An $R$ has two such line endpoints. The hub does not threaten any point.

**Disjoint zones.** At $v$ the $k$ sets

$$
A_i=\big(N[L_i]\setminus\{v\}\big)\cup\{G(L_i)\}
$$

are pairwise disjoint. Two lines through $v$ share no second point. They have equal sign and different colours. No direct line neighbor can serve both, because direct edges preserve colour. No $R$ connects them, because an $R$ joins opposite signs. A $Z$ or $Y$ touches just one line. A $G(L)$ touches only lines of the colour of $L$, and $G(L_i)$ is adjacent to none of the lines through $v$. These facts exhaust possible intersections.

**Exits from a line.** For any line $L$ used by a point, a vertex other than $L$ covers at most one of its $2k$ points. Indeed the only vertices covering a point are the point, a line through it or a branch vertex with that endpoint. Two distinct lines share at most one point, and the two endpoints of a branch have opposite signs.

## 5. Evading fewer than $2k$ cops

The robber aims to be at a point $v$ with no cop in $N[v]$ when a cop turn begins. This is possible initially. There are at least $4k^2$ points, as can be seen by using one string per single flipped bit. Each cop covers at most $2k$ points, and there are fewer than $2k$ cops.

After the cops move, none is at $v$. By disjointness, some $A_i$ has at most one cop, counting individual cops even when they share a vertex.

1. **No cop in the open neighborhood of $L_i$.** Move to $L_i$ and eliminate its occupant if present. No remaining cop covers $L_i$. After their next move no cop is on $L_i$, so the line-exit bound gives a point on this line that no cop covers. Move there.
2. **A cop in the open neighborhood of $L_i$.** That cop accounts for the entire zone. In particular neither $L_i$ nor $G(L_i)$ holds a cop. By the threat bound the cops together threaten at most $2(2k-1)<4k$ targets. Choose an unthreatened $w\in T_i(v)$ and move to $X(v,i,w)$. No cop covers this intermediate vertex, since that would put the cop within two steps of $w$. After the next cop turn no cop covers $w$. Move there.

Both choices restore the invariant, giving indefinite evasion. Thus $cc(G)\ge2k$. Together with $c(G)\le k$ and the pairing bound, this proves both equalities.

## 6. Sources and scope

The game and the doubling bound go back to [Bonato, Finbow, Gordinowicz, Haidar, Kinnersley, Mitsche, Prałat and Stacho](https://arxiv.org/abs/1308.2843). [Clow, Huggan and Messinger](https://arxiv.org/abs/2408.02225) studied cycle restrictions and obtained examples with $c=3$ and $cc=6$. [Brendle, Lacaze-Masmonteil and Ueckerdt](https://arxiv.org/abs/2612.35905) give the unrestricted equality for every $k$. Their Question 7.1 asks for the equality under the additional girth condition. The construction here uses the coordinate lines and separate bit flips to keep the escape routes available without creating triangles. A search of the literature and public proof repositories located no earlier answer to that question. Priority remains unconfirmed.
