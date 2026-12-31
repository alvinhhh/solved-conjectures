# A test on the two images for one primary step

Write functions on the right, composing left to right. Let $a:X\to X$ and $b:Y\to Y$ be total maps on nonempty sets. A primary step is a pair of maps $g:X\to Y$, $h:Y\to X$ with $gh=a$ and $hg=b$. We allow different sets so the role of each side is visible. Taking two copies of the same set gives the relation in [Araújo, Konieczny and Malheiro, (1.2) and Problem 8.6](https://arxiv.org/pdf/1301.1568v3#page=40).

Everything here works for pointed maps, with all maps and isomorphisms required to preserve the distinguished points. In particular this treats partial transformations. Add a new point $\bot$ to each set, fix it and send every undefined argument there. This identification preserves composition and gives every pointed map exactly once.

## An intermediate criterion

A primary step exists if and only if some partition $P$ of $X$ into blocks on which $a$ is constant satisfies
$$
             (X/P,\bar a)\ \cong\ (J,b|_J)
             \quad\text{for some}\quad Yb\subseteq J\subseteq Y.
$$
Here $[x]\bar a=[xa]$ and the marked block, if applicable, is the block of the marked point. The criterion is asymmetric in appearance only.

Given a step, take $P=\ker g$ (the partition into fibres) and $J=Xg$. Indeed $ag=gb$, $Yb\subseteq Xg$, and $gh=a$ makes $a$ constant on the blocks. Conversely let $g$ be the quotient map followed by the isomorphism. Set $(xg)h=xa$, a well-defined rule on $J$. It gives $(xg)hg=(xg)b$. For $y\notin J$, choose $yh$ to be any preimage of $yb$ under $g$. Then $gh=a$ and $hg=b$. In the pointed case $g$ sends the distinguished point to the distinguished point, so the rule on $J$ already forces $h$ to be pointed.

## Eliminating the points outside the images

Put $A=Xa$, $B=Yb$. On $A$ retain the action of $a$ and the numbers of outside predecessors of its points. Do the same on $B$. The following criterion only searches for a quotient and a substructure **inside** these images. All decisions outside them reduce to cardinal comparisons.

**Theorem.** A primary step exists exactly when there are

* a partition $Q$ of $A$ on each block of which $a$ is constant,
* a subset $Bb\subseteq K\subseteq B$, and
* an isomorphism $\phi:(A/Q,\bar a)\to(K,b|_K)$,

such that for every block $T$ of $Q$ the two closed cardinal intervals
$$
 \begin{aligned}
 I_T&=\left[\,|T\setminus Aa|,\quad
                 |\{x\in X\setminus A:xa\in T\}|\,\right],\\
 J_T&=\left[\,|\{y\in B\setminus K:yb=\phi(T)\}|,\quad
                 |\{y\in Y\setminus K:yb=\phi(T)\}|\,\right]
 \end{aligned}
$$
intersect. Endpoints are actual set counts, with no subtraction of infinite cardinals.

**Proof.** In the intermediate criterion let $Q$ be the restriction of $P$ to $A$. The blocks meeting $A$ are exactly the image of $\bar a$ on $X/P$. Under the isomorphism they correspond to $K=Jb$, and $Bb\subseteq Jb\subseteq B$. This gives $\phi$. All remaining blocks consist entirely of points outside $A$ and have no incoming arrows in the quotient. Each maps to a block meeting $A$.

Fix $T$. Each $u\in T\setminus Aa$ has a predecessor but none in $A$. Its predecessors must form at least one outside block, and distinct $u$ require distinct blocks since $a$ is constant on each block. At most one outside block per outside predecessor can be used. Thus the number of outside blocks mapping to the block of $T$ belongs to $I_T$. Their partners in $J\setminus K$ include every point of $B\setminus K$ mapping to $\phi(T)$ and can use no more than the points of $Y\setminus K$ mapping there. This gives $J_T$.

Conversely choose a cardinal in $I_T\cap J_T$ for each $T$. For each $u\in T\setminus Aa$, reserve one predecessor outside $A$. Enlarge the set of reserved points among the outside predecessors of $T$ to the chosen cardinality. This is possible for arbitrary cardinals by choice. For instance, for an infinite desired size one may take the union of the reserved set with any subset of the desired size. Start a separate block at each chosen point. Attach each remaining outside point to a block having the same $a$-value. There is one, since either a point of $A$ has that value or a representative was reserved. The original $Q$-blocks remain distinct. This constructs $P$.

On the other side include all points of $B\setminus K$ and enlarge separately inside each fibre outside $K$ to the chosen size. Along with $K$ these points give $J$. Every outside point has its image in $B$, and every point chosen outside $K$ has its image in $K$. Extend $\phi$ by pairing the new blocks and points over each corresponding parent. This is the required intermediate isomorphism. The distinguished points, if present, already lie in the images. This proves both directions.

## Prescribed lag

Here is a version for the equations
$$
                 ag=gb,\quad bh=ha,\quad gh=a^m,\quad hg=b^m
$$
with $m\ge1$. It searches for a single quotient isomorphism, with a recursive test in trees of depth at most $m$ and no second unknown map.

Take a partition $P$ refining $\ker a^m$ and preserved by $a$, a set $J$ with $Yb^m\subseteq J\subseteq Y$ and $Jb\subseteq J$, and an isomorphism $(X/P,\bar a)\cong(J,b|_J)$. Write $g$ for the induced map from $X$ to $J$. On $J$ set $(xg)h_0=xa^m$. This is well-defined and satisfies $bh_0=h_0a$ on $J$ and $h_0g=b^m|_J$.

For $y\notin J$ compute subsets of $X$ by the rule
$$
 F_y=\{x:xg=yb^m\}\ \cap\
               \bigcap_{z\notin J:\,zb=y} F_z a,
 \qquad F_z a=\{va:v\in F_z\}.
$$
Use $X$ for an empty intersection. No point outside $J$ has a predecessor path of length $m$, since $Yb^m\subseteq J$. Thus this recursion starts at leaves and terminates even with infinite branching. Require
$$
                       (yb)h_0\in F_y a
        \qquad (y\notin J,\ yb\in J).
$$

A lag-$m$ pair exists if and only if some such data pass. Necessity follows by taking $P=\ker g$, $J=Xg$ and observing inductively that $yh\in F_y$ off $J$. Conversely start with $h_0$ and extend in increasing order of the distance to $J$. At each outside point choose $yh\in F_y$ with $(yh)a=(yb)h$, possible first by the displayed test and then by the intersection in the recursion. The fibres enforce $hg=b^m$ and the rule on $J$ enforces $gh=a^m$. These choices need not be injective, so different predecessors cause no conflict. The [interpolation theorem](LAG.md) converts this into an exact test for $m$ primary steps on an infinite carrier.

## Other cases and distances

For partial injections, use the [two matching criteria](INJECTIONS.md) instead. In particular, at lag one, paths of more than one vertex must be matched on both sides with a change of at most one vertex. Cycles and the three ray types have separate cardinality constraints.

The [interpolation theorem](LAG.md) gives a formula for the minimum number of points needed at each step and proves that the least positive lag equals the shortest positive path length on infinite sets. On finite sets the same formula detects obstructions. The [upper bound and sharpness proof](SHARP.md) and the [construction for intermediate lengths](SPECTRUM.md) determine all possible lengths at fixed lag. See also the [prescribed shifts](PADDING.md) and [a second family of examples](FINITE.md).
