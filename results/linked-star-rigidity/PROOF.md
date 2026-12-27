# Rigidity of the strict second branch for even-linked double stars

**Theorem (AFTD OP-2592).** Fix integers $p\ge 2$ and $2\le m\le n<2m+p$. Let $T=S_{2p}(n,m)$ consist of a path on $2p$ vertices with $n$ extra leaves at one end and $m$ at the other. In every red-blue coloring of $K_{n+2m+3p-2}$ without a monochromatic copy of $T$, there are, after exchanging colors if necessary, two red cliques of sizes $n+m+2p-1$ and $m+p-1$ with all edges between them blue.

Write $k=p-1$, $a=n+p$, $b=m+p$, $g=a+b$ and $N=a+2b-2$. Thus $b\le a<2b$. The displayed coloring, called canonical below, does avoid $T$. The red components are smaller than $g=|T|$, and the smaller class of the complete blue bipartite graph has only $b-1$ vertices whereas the bipartition sizes of $T$ are $a,b$. All copies are ordinary subgraphs.

## Background and proof plan

The question is about uniqueness at one fewer vertex than the Ramsey number. [OP-2592](https://rainwangphy.github.io/aftd-platform/problems/#OP-2592) is a proposed follow-up in the AFTD problem collection. The source paper asks for the Ramsey number itself. [Karamchedu, Karamchedu, Klawe and Vindas-Meléndez](https://arxiv.org/pdf/2611.19632) give the two lower-bound colorings, the polarized-pair method, a broom estimate and the short-link Ramsey result. See especially Lemmas 1, 2, 20, §3.2, §3.3 and Theorem 31. The [AFTD proof of the Ramsey number](https://rainwangphy.github.io/aftd-platform/d/even_linked_double_star_ramsey_conjecture/) treats arbitrary spines. The proof below draws on its [maximum-degree reduction](https://rainwangphy.github.io/aftd-platform/d/even_linked_double_star_four_input_reduction/), [rooted-path argument](https://rainwangphy.github.io/aftd-platform/d/even_linked_double_star_unpolarized_root_path/), [reserved cycles](https://rainwangphy.github.io/aftd-platform/d/even_linked_double_star_reserved_cycle_upper/) and [mixed support argument](https://rainwangphy.github.io/aftd-platform/d/even_linked_double_star_mixed_support_upper/). [Liu and Chen, Theorem 2.1](https://ajc.maths.uq.edu.au/pdf/94/ajc_v94_p385.pdf) also give the two lower-bound constructions. [Li's work on the Ramsey value](https://doi.org/10.5281/zenodo.24769843) includes maximum-degree arguments, a rooted path rotation followed by a complete cut, and an analysis of accessible cycles. These are precedents for the methods here. The argument below is at $N$ throughout and treats the equality cases needed to identify the entire coloring.

First we prove rigidity from a nearly complete bipartite configuration, and settle $p=2$ using a pair of stars. For larger $p$ we find opposite centers by a degree count followed by one path rotation. After setting aside their common leaf pool, we look for a cycle on $2k$ vertices. A construction that falls short by one leaf forces identical neighborhoods. These force the canonical cut. We finish by showing how to replace the common leaf pool when it supplies too few starting vertices in one color.

## Complete cuts

Suppose a coloring without a monochromatic $T$ contains a red complete cut between sets $Q,S$ of orders at least $g-2,b-1$, respectively. Both sets are blue cliques.

* A red edge in $Q$ would supply one leaf at the $m$-leaf center in $Q$. Use an alternating spine with that center and the other center in $S$, avoiding the reserved leaf. The remaining $m-1$ leaves are in $S$, and the other $n$ leaves in $Q$. This needs $p+m-1=b-1$ and $p+n+1=a+1\le g-2$ vertices respectively.
* A red edge in $S$ gives the first two vertices of a spine beginning and ending in $S$, alternating after that edge. It uses $p+1\le b-1$ vertices of $S$, and with all leaves uses $p-1+n+m\le g-2$ vertices of $Q$.

If $|S|\ge b$, this cut already embeds the red tree. If $|Q|=g-1$, we are done. If $|Q|=g-2$ and $|S|=b-1$, the final vertex $v$ cannot have blue neighbors $q\in Q,s\in S$ simultaneously. Otherwise take a blue path on $2p-2$ vertices in $Q$ ending at $q$, append $v,s$, and use $n$ unused vertices of $Q$ and $m$ of $S$ as leaves. If $v$ is red-complete to $Q$, the red cut has sides of orders at least $a,b$, enough for $T$. Thus $v$ is red-complete to $S$, and the preceding argument applied to $Q\cup\{v\},S$ gives the canonical coloring.

## A star-pair criterion and the full four-vertex-spine case

**Theorem.** The rigidity assertion holds for every $p=2,\ 2\le m\le n<2m+2$. More generally, for every admissible $p,n,m$, it holds whenever there are disjoint red stars with leaf sets $X,Y$ of orders $a-1,b-1$ such that all $X,Y$ edges are blue. Colors may be exchanged.

**Proof.** For the general criterion let $r,s$ be the respective star centers. Let $Z=V\setminus(X\cup Y)$, so $|Z|=b$ and $r,s\in Z$. Both $X$ and $Y$ have some blue edge to $Z$.

Indeed, if $X$ were red-complete to $Z$, use an alternating red spine in $Z,X$ starting at $s$. Its $n$ leaves can be chosen from the $n-1$ unused vertices of $X$ and one vertex of $Y$. The final center in $X$ has $m$ unused leaves in $Z$. If $Y$ were red-complete to $Z$, start instead at $r$, take the alternating spine in $Z,Y$, use $n$ leaves in $X$ at $r$ and $m$ in $Z$ at the final center.

If some blue edges $xz,yz'$ with $x\in X,y\in Y,z,z'\in Z$ have $z\ne z'$, take a blue alternating spine between $x$ and $y$ in the complete cut. There remain $m-1$ leaves in $Y$ for $x$ and $n-1$ in $X$ for $y$, supplemented by $z,z'$. Consequently all blue edges from $X\cup Y$ to $Z$ meet one vertex $v\in Z$. The complete-cut result with $Q=X\cup Y$ and $S=Z\setminus\{v\}$ finishes the criterion.

The use of two stars for the four-vertex spine goes back to [Burr and Erdős, Lemma 4.1](https://users.renyi.hu/~p_erdos/1976-13.pdf#page=6). To obtain the star pair here, use Grossman's two-star forest theorem. For $u\ge v\ge1$ its diagonal Ramsey number is $\max\{u+2v,2u+1,u+v+3\}$, as restated in [Anuwiksa et al., Theorem 2.3](https://www.ejgta.org/index.php/ejgta/article/download/1624/pdf_245#page=3). With $u=a-1,v=b-1$ the three entries are $N-1,2a-1,g+1$, all at most $N$ since $a<2b$ and $b\ge4$. Swap colors to make the stars red. When $p=2$, any red $xy$ across their leaves gives the red spine $r,x,y,s$, leaving exactly $n,m$ other leaves. Hence the criterion applies. ∎

Henceforth $p\ge 3$. We first record another criterion that will let us recognize the canonical coloring in the equality cases.

## Universal vertices in a large part

For $p\ge3$, the following conditions imply that the coloring is canonical. Suppose $P,S$ partition $V$, with orders $g-1,b-1$, and $U\subset P$ has order $p$. Suppose every edge from a vertex of $U$ to any other vertex of $P$ is blue and every edge from $U$ to $S$ is red. Put $Q=P\setminus U$, so $|Q|=n+m+p-1$.

Each $s\in S$ has at most one blue neighbor in $Q$. If it had two, $v,w$, take distinct $u_1,u_2,u_3\in U$ and start a blue spine
$$
u_1,v,s,w,u_2,u_3 .
$$
Append the remaining $p-3$ vertices of $U$ with one fresh vertex of $Q$ immediately before each. Both endpoints are in $U$, and the unused $n+m$ vertices of $Q$ give the leaves.

Suppose $v\in Q$ has a blue neighbor in $S$. If it has at least $m-1$ blue neighbors in $Q$, reserve these and the outside neighbor as its leaves. Take a blue alternating spine from $v$ to a vertex of $U$ using all of $U$ and $p$ vertices of $Q$, leaving $n$ further vertices of $Q$ for leaves. Hence $v$ has at least $n+p$ red neighbors in $Q$.

If $v$ has any red neighbor $s\in S$, form a red alternating spine starting at another $s'\in S$, using $p-1$ vertices of $U$ as connectors among $p$ vertices of $S$, ending with $s,v$. Reserve $m$ red neighbors of $v$ in $Q$. Among the remaining vertices of $Q\setminus\{v\}$, at least $n+p-3\ge n$ are red neighbors of $s'$. This is impossible. Therefore $v$ is blue-complete to $S$. Every edge between $P\setminus\{v\}$ and $S$ is now red by the first paragraph. This is impossible by the last-vertex argument of the complete-cut result, since $v$ has blue neighbors both in $U$ and in $S$. If no such $v$ exists, the complete-cut result applied to $P,S$ gives the required coloring.

## Existence of opposite centers

An **anchor set** consists of $n+1$ vertices with two distinct centers outside the set, one joined in red to the whole set and one joined in blue to the whole set.

**Claim.** For $p\ge 2$, $m\ge2$, and $m\le n<2m+p$, any red-blue coloring of $K_N$ without a monochromatic copy of the linked tree has two distinct centers with $n+1$ common opposite-color anchors.

Write $k=p-1$, $h=k+m$, $e=2m+k-n\ge 0$. The order is $N=n+2m+3p-2=4h+1-e$, and the forbidden tree consists of a spine on $2k+2$ vertices with $n$ and $m$ additional leaves at its two ends. Assume there are no anchors. Pick a vertex $r$ maximizing its degree over all vertices and both colors, and name that color red. Write
$$
 X=N_R(r),\quad Y=N_B(r),\quad
 |X|=n+k+t=2h-e+t,\quad |Y|=2h-t.
$$
Then $2t\ge e$ since $|X|\ge |Y|$, and every color degree is at least $|Y|$ by maximality and complementation. Each vertex other than $r$ has at most $n$ blue neighbors in $X$. In particular
$$
 \delta_R(X)\ge k+t-1,\qquad d_R(y,X)\ge k+t\quad(y\in Y).
$$
If $t\ge h+1$, then $\delta_R(X)\ge2k+m$. Take a red path of $2k+1$ vertices in $X$, prepend $r$, and give the other end $m$ unused red leaves in $X$. This leaves at least $n$ there for $r$. Hence $t\le h$.

### A degree count

We first establish the estimate
$$
 e_R(X,Y)\ge (h+1)|Y|. \tag{1}
$$
Set $H=h-t$. For $t\le k$, put $j=k+1-t\ge1$. There is no red path on $j$ vertices in $Y$ with $m$ additional leaves at one end. Otherwise continue backwards from its other end through $k+t$ vertices of $X$, possible by the two minimum degree bounds above. Prepending $r$ gives a red spine with $n$ unused vertices of $X$ for $r$. The resulting average red degree bound inside $Y$ is $H-1$ by [the broom estimate, Lemma 20](https://arxiv.org/pdf/2611.19632#page=18).

Here is a short justification. If a component has average degree greater than $H-1$, take a vertex there of degree at least $H=m+j-1$. For $j=1$ it gives the forbidden star. For $j\ge2$ we have $H\ge3$, and the [Erdős–Gallai cycle theorem](https://users.renyi.hu/~furedi/PUBS3/furedi_238_kostochka_ruthluo_verstraete_Erdos-Gallai-stability_II.pdf#page=1) gives a cycle of length at least $H$ in this component. Follow a shortest path from the chosen vertex to the cycle and continue around it, stopping once $j$ vertices have been seen. There remain $m$ unused neighbors at the first vertex.

For $k<t\le h$, a vertex $y$ with $H$ red neighbors in $Y$ would finish the tree. Use $2k$ vertices of $X$ as a red path ending next to $y$, and prepend $r$. Besides its $H$ leaves in $Y$, the vertex $y$ can take $m-H=t-k$ additional leaves in $X$, since $d_R(y,X)\ge k+t$. Again $n$ leaves remain for $r$. If $H=0$ this already contradicts nonemptiness of $Y$. Otherwise the average red degree inside $Y$ is again at most $H-1$.

All vertices of $Y$ have total red degree at least $|Y|$, and none is red to $r$. This gives (1). If $t=0$, then $e=0$ and $r$ also has maximum blue degree. Applying (1) with colors exchanged gives over $|X||Y|$ total edges across the cut, impossible.

Assume $t\ge1$. Equation (1) ensures that some $x_0\in X$ has at least $H+1$ red neighbors in $Y$, since
$$
 (h+1)|Y|-H|X|=2h-t+t^2+e(h-t)>0.
$$
If $t>k$, take a red path on $2k+1$ vertices of $X$ ending at $x_0$ and prepend $r$. At $x_0$ use $H+1$ leaves in $Y$ and $t-k-1$ in $X$, possible since $\delta_R(X)\ge k+t-1$. The remaining $n$ vertices in $X$ serve $r$. It remains to handle $1\le t\le k$.

### A path rotation

Call a vertex of $X$ high if it has at least $H+1$ red neighbors in $Y$. Consider red paths on $X\cup Y$ starting at a high vertex, ending in $Y$, and with no two consecutive vertices of $X$.

If one such path uses at least $j=k+1-t$ vertices of $Y$, truncate it at the $j$th such vertex. It uses at most $j$ vertices of $X$. Append a fresh red neighbor in $X$, possible because $k+t\ge j+1$, then continue greedily in $X$ until a total of $k+t$ vertices of $X$ have been used. Reverse and prepend $r$. This is a red spine with $n$ unused leaves in $X$ for $r$ and at least $H+1-j=m$ unused leaves in $Y$ for the high end.

Take a path $P$ as above with the largest number $\ell$ of vertices of $Y$. It exists by the edge from $x_0$, so $1\le\ell\le k-t$. Write $y$ for its final vertex, $U=Y\setminus V(P)$, and let $L$ be the set of vertices of $X$ without a red edge to $U$. Put $K=X\setminus L$. Let $q$ be the number of vertices of $P$ in $K$. The first vertex is one of these since $H+1>\ell$.

Maximality rules out red edges from $y$ to $U$. All red neighbors of $y$ in $K$ lie on $P$, as otherwise one could append such a neighbor and then one of its red neighbors in $U$. For each vertex $x$ of $P$ in $K$ other than the first, its predecessor $z$ belongs to $Y$ and $zy$ is blue. Indeed, if $zy$ is red, follow $P$ up to $z$, jump to $y$, traverse the intervening portion in reverse back to $x$, and append a red neighbor of $x$ in $U$. This is an allowed path with one more vertex in $Y$. These $q-1$ predecessors are distinct. Consequently
$$
 |Y|\le d_R(y)\le |L|+q+(\ell-1)-(q-1)=|L|+\ell .
$$
But $U$ is nonempty and blue-complete to $L$, giving $|L|\le n$ by absence of anchors with $r$. Thus
$$
 n\ge |L|\ge 2h-t-\ell\ge2h-k=n+e.
$$
Thus $e=0$ and equality holds throughout the last display. Every vertex in $U$ is red-complete to $K$, since it already has $n$ blue neighbors in $X$. We have $|K|=k+t\ge j+1$ and $|U|=n\ge H+1$. Thus every vertex in $K$ is high, and alternating between $K$ and $U$ gives the forbidden path with $j$ vertices in $Y$. This proves the claim.

## Supported vertices and the cycle

The method uses the fact that a monochromatic cycle on $2k$ vertices can be unwrapped into a spine once we prepend a center and one of its leaves. Failure to complete the other end restricts the colors of its edges outside the cycle. Say that vertices $r,b_0$ have a common anchor set $A$ of order $n+1$ if $r$ is red-complete and $b_0$ is blue-complete to $A$, both outside it. Fix such a set. Let $W=V\setminus(A\cup\{r,b_0\})$, of order $3k+2m-2$. Call a vertex of $W$ red-supported if it has any red neighbor in $A$, and pure red if all of $A$ is red to it. Use the analogous definitions in blue. A vertex supported in both colors is mixed.

### A cycle with an accessible last vertex

Take any red cycle $C\subset W$ of order $2k$, let $D=W\setminus C$ and $D^+=D\cup\{b_0\}$. Thus $|D|=k+2m-2$. Define
$$
E=\{x\in C:d_R(x,D^+)\le m-1\}.
$$
Each $x\in E$ has at least $k+m$ blue neighbors in $D^+$, hence at least $k+m-1$ in $D$. Two such vertices have at least $k$ common blue neighbors in $D$. The latter two facts still hold with any one vertex removed from $D^+$ in place of $b_0$.

Call a start possible if some $x\in E$ has a blue neighbor $d\in D^+$ supported in blue, and there is a different $b'\in D^+$ blue-complete to $A$. In this definition $b_0$ itself counts as blue-supported and blue-complete.

**Claim.** If $|E|\ge k$ and a start is possible, the coloring is canonical.

Choose $a_0\in A$ with $a_0d$ blue. For any sequence of $k$ distinct vertices $x_1=x,x_2,\ldots,x_k$ of $E$, the blue spine
$$
b',a_0,d,x_1,d_2,x_2,\ldots,d_k,x_k
$$
exists. Choose each $d_i$ greedily from the at least $k$ common neighbors in $D^+\setminus\{b'\}$, avoiding $d$ and all previous choices. At $b'$ use the $n$ leaves of $A\setminus\{a_0\}$. At $x_k$ there are at least $m-1$ unused blue neighbors in $D^+$. Consequently there must be exactly $m-1$, all $k+1$ vertices of $D^+$ on the spine are blue to $x_k$, and all edges from $x_k$ to $r$ or unused vertices of $C$ are red. In particular $x_k$ is blue to $d$, so it too is an available first vertex, with the same $d,b'$. In detail, with the original first vertex fixed, any other vertex of $E$ can be put last, since $k\ge2$. Having shown it can now be first with the same $d,b'$, put the original first vertex last. Thus every member of $E$ can occupy either position and has exactly $m-1$ red neighbors in $D^+$. Moreover every member of $E$ is blue to $b_0$: if $b_0\ne d$, repeat with $b'=b_0$, and otherwise this already follows. In particular each has exactly $m-1$ red neighbors in $D$.

**Case 1.** $|E|\ge k+1$. We can put any member of $E$ last and omit any other prescribed member of $E$. The endpoint condition therefore shows all edges from $E$ to the rest of $C$, including the other members of $E$, are red. Every $x\in E$ must be pure red. Otherwise start at $b_0$, follow $k+1$ distinct vertices of $E$ ending at $x$, inserting $k$ distinct common blue neighbors in $D$ between successive vertices. This blue spine leaves $m-1$ or more blue neighbors of $x$ in $D$, and we can give $x$ a blue leaf in $A$ and $b_0$ the other $n$ anchors.

For any $z\in C$, a spanning red path of $C$ begins in $E$ and ends at $z$. Indeed at most $k-1$ vertices lie outside $E$, so separate them by vertices of $E$ in such an ordering. Prepending $r,a_0$ and using the other anchors as leaves shows $z\in E$, since otherwise $z$ has $m$ red leaves in $D^+$. Thus $C=E$.

All vertices of $C$ have the same red neighborhood $F$ in $D$. If two vertices $x,y$ had different ones, take a red spine from $x$ to $y$ using $C\cup\{r\}$ and one anchor, possible since all edges there are red. Give $y$ all its $m-1$ red neighbors in $D$ and one remaining anchor, and $x$ a red neighbor in $D$ outside that set plus the other $n-1$ remaining anchors. This is forbidden. Now $C\cup\{r\}\cup A\cup F$ has order $g-1$, and any $p$ vertices of $C$ are universal there in red with all outside edges blue. The universal-vertices argument applies after a color exchange.

**Case 2.** $|E|=k$. Rename $b'$ as the blue center and put $D'=D^+\setminus\{b'\}$, so $d\in D'$ and $|D'|=k+2m-2$. Write $J=C\setminus E$. All $E,J$ edges are red, and each $j\in J$ has at least $m$ red neighbors in $D^+$. No member of $E$ is red-supported, since we could start at $r$, use one anchor and then an alternating spanning path from that member of $E$ to a vertex of $J$. Thus $E$ is pure blue.

All edges from $b'$ to $J\cup\{r\}$ are red. A blue one would give a spare leaf at $b'$ in the displayed blue spine, freeing one of its $n$ anchor leaves to finish the last center. Every $j\in J$ is red-supported. Otherwise use the blue spine
$$
j,a_0,b',x_1,d_2,x_2,\ldots,d_k,x_k .
$$
Only $k-1$ vertices of $D'$ are used, so $x_k$ has at least $m$ remaining blue leaves there, and $j$ has the other $n$ anchors. A red edge inside $E$ is also impossible. It gives a red spanning path of $C$ between two vertices of $J$, alternating apart from this one edge, again usable after $r$ and an anchor.

Put $U=E\cup\{b'\}$. This blue clique is blue-complete to $A$ and red-complete to $J\cup\{r\}$. Also $b'$ has at most $m-1$ red neighbors in $D'$. Otherwise start a red spine with $r$, an anchor and any red-supported vertex of $J$, then alternate through the remaining vertices of $J$ using $k-1$ vertices of $E$ as connectors, and end at $b'$. Thus each member of $U$ has at least $k+m-1$ blue neighbors in $D'$.

These blue neighborhoods coincide. Indeed take the displayed blue spine of the claim from $b'$ to any given $x_k\in E$. If the union of the two endpoint neighborhoods in $D'$ has size at least $k+m$, after removing the $k$ used vertices of $D'$ there remain at least $m$ in the union and at least $m-1\ge1$ at each endpoint. Give $x_k$ precisely $m-1$ of these leaves and $b'$ one distinct leaf, possible by the two-set form of Hall’s condition. The unused $n$ anchors supply one more leaf at $x_k$ and $n-1$ at $b'$. Thus the common neighborhood $H$ has size $k+m-1$. Consequently $U\cup A\cup H$ has order $g-1$ and $U$ is universal there in blue, with all outside edges red. This proves the claim.

### Choosing the cycle and dealing with few low-degree vertices

**Support lemma.** If both colors have at least $k$ supported vertices in $W$, then the coloring is canonical.

Except in the shared two-vertex case below, for each color reserve $m-1$ supported vertices, including a pure one if possible. If no pure one exists, reserve $m$ supported vertices instead. In either case if there are fewer than requested, reserve all supported vertices in that color.

We can use at most $2m-2$ vertices in total. The only issue is when a color lacks pure vertices. All of its supported vertices are mixed and all of $W$ supports the opposite color. If both colors lack pure vertices, use the same $m$ vertices for each. Otherwise, when we need $m$ mixed vertices and $m\ge3$, reuse one for the other color alongside a pure representative. For $m=2$, if two mixed vertices are required, reserve just those two for both colors. This gives $m$ representatives of each, so neither color needs a pure representative.

At least $3k$ vertices remain. Choose a monochromatic cycle of order $2k$ among these, using $R(C_4,C_4)=6$ and [the even-cycle bound](https://doi.org/10.1016/0012-365X(74)90151-4) $R(C_{2k},C_{2k})=3k-1$ for $k\ge3$. Interchange the colors and the centers if necessary to call this cycle red. Use $C,D,D^+,E$ as above. Put $e=|E|$ and let $R_D,B_D$ denote the red- and blue-supported vertices in $D$.

If $e\ge k$ we look for a start. For $|B_D|\ge m$ take a blue neighbor in $B_D$ of any given $x\in E$ and use $b'=b_0$. If $|B_D|=m-1$ with a pure blue member, take a blue neighbor in $B_D\cup\{b_0\}$ and choose a different pure blue vertex of this union as $b'$. In both cases the preceding claim applies. Otherwise all blue-supported vertices of $W$ lie in $D$, by the reservation rule. Hence $C$ is pure red and $k\le|B_D|\le m-1$. If there is no start, all edges between $E$ and $B_D$ are red. In fact $E=C$, since a spanning path around the red cycle can start after $r$ and a suitable anchor and end at any desired vertex, which therefore cannot have $m$ red neighbors in $D^+$. Alternate $k+1$ vertices of $C$ with $k$ of $B_D$, beginning and ending in $C$, and append an anchor. The first center gets the other $n$ anchors and the last gets $r$ and $m-1$ unused members of $D\setminus B_D$, all pure red. This is a contradiction.

Assume henceforth $e<k$. Let $I$ consist of red-supported vertices on $C$ and let $M$ consist of cycle vertices with a red neighbor in $R_D$. Use indices modulo $2k$. Two rotations give
$$
 I\pm1\subseteq E,\qquad M\pm2\subseteq E.
$$
For the first inclusion prepend $r$ and an appropriate anchor to a spanning path around the cycle starting in $I$, with the other $n$ anchors as leaves at $r$. The last vertex cannot have $m$ red neighbors in $D^+$. For the second, if $z\in M$ has a red neighbor $w\in R_D$, use $r$, an anchor red to $w$, then $w,z,z+1,\ldots,z-2$ around the cycle. The omitted vertex $z-1$ is a red cycle neighbor of $z-2$ and replaces the lost leaf if the last vertex was red to $w$. Both orientations work.

Write $L=C\setminus M$, blue-complete to $R_D$. We have $|L|\ge2k-e\ge k+1$, $|I|\le e<k$, so at least two members of $L$ are pure blue.

If $|R_D|\ge k$, there are two possibilities.
* For $|D\setminus R_D|\ge m-1$, alternate $k+1$ members of $L$ with $k$ of $R_D$, using pure blue ends. Append any anchor. The first center takes the other $n$ anchors, and the last takes $b_0$ and $m-1$ vertices of $D\setminus R_D$.
* Otherwise $|R_D|\ge k+m$, and $|B_D|\ge m-1$ (otherwise all blue-supported vertices are in $D$, forcing $I=C$). Thus $B_D$ contains a member $w$ of $R_D$. Start at $b_0$, use an anchor blue to $w$, and alternate $k$ members of $R_D$ with $k$ members of $L$, starting at $w$. The first center takes the other anchors and the last takes $m$ unused vertices of $R_D$.

Thus $|R_D|<k$. Now $I\ne\varnothing$ since $|I|+|R_D|\ge k$. The two translates $I+1,I-1$ cannot coincide, since invariance under addition by two forces at least $k$ vertices. Thus $e\ge |I|+1\ge2$. In particular $k\ge3$ now. Put $\ell=k-e\ge1$, so $|R_D|\ge\ell+1$. Also $|L\setminus E|\ge2k-2e=2\ell$.

There are **two distinct** $x,y\in E\cap L$. Indeed the step-two graph on the indices is the union of two $k$-cycles. On either cycle the selected positions in $E$ form proper runs, since $e<k$. Each end of each run lies outside $M$ by the two inclusions for $M$. Since $e\ge2$, the runs supply at least two distinct ends.

Build a blue alternating path with $k$ vertices in $C$ and $k$ in $D^+$, beginning in $D^+$. Order the cycle vertices as
$$
 x,\quad \ell\text{ distinct vertices of }L\setminus E,\quad y,\quad E\setminus\{x,y\}\text{ in any order}.
$$
Use $\ell+1$ distinct vertices of $R_D$ in the gaps from $x$ through $y$. Put before $x$ a blue neighbor in $D^+\setminus R_D$, which is possible as this set has at least $2m$ elements, all pure blue. Fill the remaining gaps greedily in $D^+$, as every pair from $E$ has at least $|D^+|-2(m-1)=k+1$ common blue neighbors there.

Since $|I|<k$, at least one of the $k$ unused cycle vertices is pure blue. **Use this vertex as the initial center**, followed by any anchor and the constructed path. The initial center has the other $n$ anchors as leaves. The last vertex belongs to $E$ and has at least $k+m$ blue neighbors in $D^+$, only $k$ of which could be on the spine. This is the forbidden tree. ∎

## When support is deficient

Take an anchor set, whose existence was proved above. It suffices to find any such set with both support counts at least $k$. Otherwise exchange colors so fewer than $k$ members of $W$ are red-supported. Let $H$ consist of all vertices outside $A$ blue-complete to $A$, including $b_0$. Then
$$
 |H|\ge(3k+2m-2)-(k-1)+1=2k+2m.
$$

### Short arms, $n<k$

Set $d=k-n\ge1$. In the blue graph on $H$, no union of at most two vertex-disjoint paths has at least $2d+1$ edges. Otherwise trim to exactly that many edges and add singletons to obtain $n$ disjoint paths, using $n+2d+1$ vertices in total. Put one path in each gap between the $n+1$ anchors. This blue spine has $2n+2d+2=2p$ vertices, and at least $n+2m-1\ge n+m$ vertices remain in $H$ for leaves at the two anchors.

**Two low-degree vertices.** There are red-adjacent $h,u\in H$, each of blue degree at most $d$ inside $H$.

To prove this, write $F$ for the blue graph on $H$, and let $L$ be its vertices of degree at most $d$. Suppose $L$ is a clique, allowing the empty set. Add one universal vertex $s$ to $F$, obtaining a connected graph $F^+$. Any path in $F^+$ has at most $2d+2$ edges, since deleting $s$ costs at most two edges and leaves at most two paths in $F$.

Recall that in a connected graph, a longest path $v_1,\ldots,v_q$ that is not spanning has nonadjacent ends and their degrees sum to at most $q-1$. Indeed all their neighbors are on the path. If the sum is greater, some $i<q$ satisfies both $v_1v_{i+1}$ and $v_iv_q$ being edges. This closes a cycle on the path vertices, as does an edge joining the ends. Connectivity then gives a longer path.

A longest path in $F^+$ is not spanning, since $|H|\ge2d+2n+2m$. Its ends cannot both be outside $L$, since each such vertex has degree at least $d+2$ in $F^+$. They cannot both be in the clique $L$. Write its ends as $v_1\in L$ and $v_q\notin L$.

For every neighbor $v_j$ of $v_1$, the path
$$
 v_{j-1},v_{j-2},\ldots,v_1,v_j,v_{j+1},\ldots,v_q
$$
is again longest. Its first vertex belongs to $L$, since the other end is still outside $L$. The distinct predecessors thus give $\deg_{F^+}(v_1)\le |L|$. Equality holds since $v_1$ already sees the rest of $L$ and $s$. Hence every member of $L$ can be made the first endpoint with $v_q$ fixed. Applying the same degree bound to each gives **no edges in $F$ from $L$ to its complement**.

Now $F-L$ is nonempty (the universal vertex cannot be an end of this nonspanning longest path) and has minimum degree at least $d+1$. If disconnected, take a longest path in each of two components. Each has at least $d+1$ edges. If connected, a longest path either has at least $2d+2$ edges by the degree-sum argument, or spans. In the latter case add a spanning path of the clique $L$ to obtain $|H|-2$ edges in two paths. Every case contradicts the initial path bound, proving the assertion.

**Changing anchors.** Put $S=N_R(h)\cap H$, which contains $u$, and $B=V\setminus A$. We have
$$
 |S|\ge 2k+2m-1-d=k+n+2m-1,\qquad |B|=3k+2m.
$$
If some $w\in S$ has at least $d+1$ blue neighbors in $B$, fix $d$ of them avoiding $u$. They also avoid $h$. Take $n+1$ new anchors in $S$ containing $u,w$ (possibly equal) and avoiding these neighbors, possible since $|S|-d\ge n+1$. Use $h$ as red center and one old anchor as blue center. The other $n$ old anchors and the $d$ fixed neighbors provide $k$ blue-supported vertices. Among the remaining vertices in $H$, at most $d$ miss a red edge to $u$, so at least
$$
 |H|-(n+1)-1-d\ge k+2m-2\ge k
$$
are red-supported. The support lemma gives the conclusion.

**Building the spine directly.** Otherwise every member of $S$ has at most $d$ blue neighbors in $B$. Choose a red edge $z'z$ in $S$, possible since $|S|>d+1$. Take $X\subset S\setminus\{z'\}$ of size $k+1$ containing $z$, and let $Y=B\setminus(X\cup\{z'\})$. In the red bipartite graph between $X,Y$,
$$
 |Y|=2k+2m-2,\qquad \deg_Y(x)\ge |Y|-d=k+n+2m-2=:\delta
 \quad(x\in X).
$$
Thus $|X|\le\delta$ and $|Y|\le 2\delta-2$. [Jackson's cycle theorem](https://arxiv.org/pdf/1905.03758v1#page=1) gives a cycle covering $X$. A proof is included below. Delete a cycle neighbor of $z$ in $Y$ and prepend $z'$ to the resulting path from $z$. This is a red spine on $2k+2$ vertices, both ends in $S$. Each end sees in red at least
$$
 |B|-(2k+2)-d=n+2m-2\ge n+m
$$
unused vertices of $B$, enough for disjoint leaves. This contradicts avoidance of $T$.

### Longer arms, $n\ge k$

Each vertex of $H$ has at most $k-1$ blue neighbors there. Otherwise reserve $k$ such neighbors of a vertex $h$, then alternate a blue spine between $H,A$ beginning at $h$ and avoiding those reserves. The $k$ reserves and $n-k$ unused anchors give the leaves at $h$. At the other endpoint at least $|H|-k-p\ge2m-1$ vertices in $H$ remain.

For $k\le n\le k+2m-2$, take $n+1$ red neighbors of any $h\in H$ inside $H$ as new anchors, possible since $d_R(h,H)\ge |H|-k$. Use $h$ as red center and an old anchor as blue center. The other $n\ge k$ old anchors are blue-supported. All $|H|-n-2\ge k$ remaining vertices of $H$ are red-supported by the blue degree bound, so the support lemma applies.

For $n=k+2m-1$ or $k+2m$, we have $|A|\ge b$. If $|H|\ge a$, the blue cut embeds $T$. The only remaining case has $n=k+2m$, $|H|=a-1$ and $|A|\ge b+1$. Any blue edge from an anchor to another vertex outside $H$ would supply the missing leaf for that anchor as the $n$-leaf center on an alternating spine in $A,H$. This works even for an edge inside $A$, since that leaf can be avoided when selecting the $b$ required vertices of $A$. Thus $A$ is a red clique red-complete to $Z=V\setminus(A\cup H)$, where $|Z|=k$.

If $zh$ is a red edge between $Z,H$, start a red path in $A$ and alternate through $A,Z$ to end at $z$ in position $k$, using an extra consecutive anchor at the start when $k$ is odd. The first vertex has $|A\cup Z|-k=n+1$ unused red neighbors there. Continue across $zh$ and greedily through $H$, using $k+2$ vertices there including $h$. Even at the last vertex there are at least $|H|-(k+2)-(k-1)=2m-1$ available red neighbors in $H$. This gives a red copy. Otherwise $H$ is blue-complete to $A\cup Z$ of order $a$, and $|H|=a-1\ge b$, giving a blue copy. This finishes the proof. ∎

## Covering a side in a bipartite graph

Here is the needed version of Jackson's theorem, with the insertion argument included for completeness. Let $2\le |X|\le\delta$, $|Y|\le2\delta-2$, with every $x\in X$ having at least $\delta$ neighbors in $Y$. Two rows of $X$ have at least two common neighbors, giving the base cycle. Suppose a cycle covers $t<|X|$ rows $x_i$, with $y_i\in Y$ between $x_i,x_{i+1}$ in cyclic order. Take a new row $v$ and let $I=\{i:vy_i\text{ is an edge}\}$.

If $I$ is empty, replace any $y_i$ by two different common neighbors, one for $x_i,v$ and one for $v,x_{i+1}$, with $v$ between them. Otherwise, if insertion fails, the unused neighborhoods of $v$ and of the rows $x_i$ for $i\in I$ must be pairwise disjoint. Indeed a common unused neighbor of $v,x_i$ inserts $v$ just before $y_i$. For a common unused neighbor $w$ of $x_i,x_j$, $i,j\in I$ distinct, follow $x_i,w,x_j$, reverse along the cycle to $x_{i+1}$, then take $y_i,v,y_j,x_{j+1}$ and the remaining forward arc back to $x_i$. This includes adjacent indices, allowing a trivial arc. Disjointness would give
$$
 2\delta-2-t\ge |Y|-t\ge\delta-|I|+|I|(\delta-t)
 =\delta+|I|(\delta-t-1)\ge2\delta-t-1,
$$
impossible since $t\le\delta-1$ and $|I|\ge1$. This proves the covering claim.
