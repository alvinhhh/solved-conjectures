# Failure of transitivity for strong o-conjugacy

**Both answers to [Problem 6.13 of Araújo, Kinyon, Konieczny and Malheiro, *Four Notions of Conjugacy for Abstract Semigroups*, arXiv:1503.00915v2, p. 33](https://arxiv.org/pdf/1503.00915v2#page=33) are negative.** Transitivity fails in the full transformation monoid on a countably infinite set, even for three transformations with connected graphs. It also fails in a countable regular monoid of maps each having a finite bound on its fibre sizes.

The related questions about the **existence** of mutually inverse witnesses have positive answers for [compact power closures](COMPACT.md) and for [c-conjugacy in epigroups](STRONG.md). The [separation theorem](SEPARATION.md) and its [application to products in subgroups](PRODUCTS.md) give the containment tests in Problem 6.15.

We compose maps in order of application. Strong o-conjugacy $a\sim_{so}b$ asks for $g,h\in S^1$ such that
$$
ag=gb,\qquad bh=ha,\qquad ghg=g,\qquad hgh=h.
$$
In particular, in a transformation monoid $g$ carries every arrow of $a$ to an arrow of $b$, and $h$ does the reverse. We present countably infinite carriers separately and transport each by a bijection to the same set $\mathbb N$. A map between two of the carriers then becomes a self-map of $\mathbb N$, with composition and all the displayed identities preserved. In both constructions below, homomorphisms preserve the lengths of directed paths. A repetition in the image of a path would produce a directed cycle in the target, and there are no such cycles.

## Retracts

For a unary system $(X,a)$ a retract is a nonempty invariant subset $D$ with a map $p:X\to D$ fixing $D$ and commuting with the operation. The classical theory includes criteria for such retracts in terms of degrees and components. See [Jakubíková-Studenovská and Pócs, *Some properties of retract lattices of monounary algebras*, Theorems 2.1 and 2.2](https://doi.org/10.2478/s12175-012-0002-4). We give the argument needed here directly.

In a full transformation monoid, $a\sim_{so}b$ **if and only if the two systems have isomorphic retracts**. Indeed, $gh$ and $hg$ are idempotents commuting with $a$ and $b$ respectively. Their images are retracts, and the restrictions of $g$ and $h$ to those images give inverse isomorphisms. Conversely, retract onto the first subset and apply its isomorphism to the second to define $g$. Retract onto the second subset and apply the inverse to define $h$. The two composites are the retractions, so all four identities hold. In particular, when one system is itself a retract of the other, the inclusion and retraction witness strong o-conjugacy.

## Connected examples

For an unbounded set $L$ of positive integers let $A_L$ have a ray
$$
r_0\longrightarrow r_1\longrightarrow r_2\longrightarrow\cdots
$$
and for every $\ell\in L$ a separate arm of $\ell$ edges ending at $r_0$. Thus $z_{\ell,j}$ maps to $z_{\ell,j-1}$ for $1\le j\le\ell$, where $z_{\ell,0}=r_0$. This is the whole system. Its underlying undirected graph is connected.

For unbounded $L,M$ we claim
$$
                   A_L\sim_{so} A_M
                 \quad\Longleftrightarrow\quad
                   L\cap M\text{ is unbounded}.
$$
In the reverse direction both systems retract onto $A_{L\cap M}$. Fix its vertices and send every other arm to a retained arm at least as long, preserving the distance to $r_0$.

For necessity let $g,h$ witness the relation. The only vertices admitting paths into them of arbitrarily large finite length are on the ray. Thus $g$ sends the first ray to the second by a shift $p\ge0$ and $h$ shifts back by $q\ge0$. Evaluating $ghg=g$ at $r_0$ gives $2p+q=p$, so both shifts vanish.

The first vertex of any arm at distance one from $r_0$ must now map to such a vertex. Each further preimage must follow the same target arm. Thus $g$ sends an arm of length $\ell$ into one of length $m\ge\ell$, preserving distance, and $h$ sends that entire arm into one of length $k\ge m$. By $ghg=g$ the vertex at distance one on the $k$-arm maps to the vertex at distance one on the $m$-arm. Hence $g$ sends the whole $k$-arm there, so $k\le m$. We have found $k=m\in L\cap M$ at least as large as any prescribed $\ell\in L$.

Take the even positive integers, all positive integers, and the odd positive integers in that order. The criterion gives the two adjacent relations and excludes the third. The full monoid is regular, since choosing one preimage of every image point gives a right inverse on the image which can be extended arbitrarily.

## Bounded fibres

For each integer $k\ge2$ form a ray $r_0,r_1,\ldots$ with one separate arm of length $kn$ ending at $r_n$ for every $n\ge1$. Call this system $B_k$. Its map is at most two-to-one. A homomorphism $B_k\to B_j$ exists exactly when $k\le j$.

Indeed, if $k\le j$, send rays identically and match the arms at each index by distance from the ray. This is injective. Conversely, the image of the ray eventually runs along the target ray, taking $r_n$ to $r_{n+d}$ for a fixed integer $d$ and all sufficiently large $n$. The longest directed path ending at $r_t$ in $B_j$ has length $jt$, since each arm at $r_s$ with $s\le t$ contributes at most $js+t-s\le jt$, and the ray itself contributes at most $t$. The image of the path of length $kn$ gives $kn\le j(n+d)$ for all large $n$, forcing $k\le j$.

Take disjoint unions $A,B,C$ of the $B_k$ for even $k\ge2$, all $k\ge2$, and odd $k\ge3$, respectively. Both $A$ and $C$ are retracts of $B$. Fix each retained component and embed each missing $B_k$ into $B_{k+1}$ as above. Both retractions are at most two-to-one. Yet even in the full monoid no witnesses $g,h$ can relate $A$ and $C$. A homomorphism sends each connected component into one component. Starting from a component of $A$ with index $k$, the successive images under $g,h,g$ have indices $j,l,j$ since $ghg=g$. The component criterion gives $k\le j\le l\le j$, although $j$ is odd and $l$ even.

The self-maps each of whose fibres has size bounded by a finite constant depending on the map form a monoid, since bounds multiply. For any such map $f$ choose a preimage for each point of its image and fix every point outside its image. The resulting map $u$ is at most two-to-one and satisfies $fuf=f$. The monoid is therefore regular. Finally start with the submonoid generated by the three transformations and the two pairs of witnesses. At each step adjoin one such $u$ for every current element and take the generated submonoid. The union over countably many steps is countable and regular. It still contains the adjacent witnesses, and no witness for the missing relation can appear since none exists in the full monoid.
