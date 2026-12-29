# Partial inner automorphisms of three finite transformation monoids

[Question and scope](README.md) · [Six regressive families](PRODUCTS.md) · [Finite checks](verify.py)

Let $X=\{1,\ldots,n\}$ with $n\ge1$. Write $PT_n$ for all partial maps on $X$, $PO_n$ for those nondecreasing on their domain, and $O_n$ for the total members of $PO_n$. Domains can have gaps. We use right actions as in [Section 5](https://arxiv.org/pdf/2605.00041v1), so $x(ab)=(xa)b$, including propagation of undefined values. For a monoid $S$, put

$$
 D_s=\{a\in S:sa=a=as\},\qquad
 \varphi_{g,h}\colon D_{gh}\longrightarrow D_{hg},\quad a\mapsto hag.
$$

The inverse is $\varphi_{h,g}$. These partial bijections generate $\operatorname{Inn}(S)$, with factors applied from left to right. We give exact normal forms, multiplication, and counts of elements and idempotents for these three cases of Problem 7.8.

## 1. Partial maps

The empty map $0$ belongs to both partial monoids. A **configuration** consists of a nonempty label set $A\subseteq X$ and a nonempty family $\mathcal H$ of disjoint nonempty subsets of $X$ called blocks. Points outside the blocks are permitted. In the ordered case $PO_n$ we require

* the blocks are linearly ordered, with every point of an earlier block less than every point of a later one,
* if $a\in A$ and $\min H\le a\le\max H$ then $a\in H$.

Put $r=|A|+\#\{H\in\mathcal H:H\cap A=\varnothing\}$. A **code** pairs two configurations by bijections of the labels and of the blocks preserving and reflecting membership of each label in each block. In the ordered case both bijections are increasing and preserve the relative positions left, inside and right of every label with respect to every block. Thus the two ranks $r$ agree.

The domain $D(A,\mathcal H)$ consists of maps in the given monoid which take their values in $A$, are undefined off the union of the blocks and are constant or entirely undefined on each block. A code transfers each assignment of a value to its corresponding block, using the label bijection, and transfers undefined assignments unchanged. This gives a partial bijection because the inverse code does the reverse, and in the ordered case both transfers preserve nondecreasing assignments.

**Theorem 1.** For $PT_n$ and $PO_n$ the following list gives every element of $\operatorname{Inn}(S)$ exactly once.

1. Global conjugations by permutations in $S$, only the identity for $PO_n$.
2. The partial identity on $\{0\}$.
3. All codes with $r<n$.

The inverse interchanges the two configurations and inverts the two bijections. The multiplication rule is given below.

### Generators

Write $s=gh$ and $t=hg$. For each directed cycle of $s$ take its basin, the points whose forward orbit reaches that cycle. A point whose orbit becomes undefined lies in no basin. The equation $sa=a$ says exactly that $a$ is constant, allowing the undefined assignment, on each basin and undefined elsewhere. Indeed, the equation propagates equality along every defined step and forces an undefined assignment where iteration stops. The equation $as=a$ says that all assigned values are fixed points of $s$. Thus the configuration consists of the basins with the fixed points as labels, unless there is no fixed point, in which case the domain is $\{0\}$.

For $PO_n$ every cycle is a fixed point. Iteration from any two basin points preserves their order weakly, so their eventual fixed points are nondecreasing. Each fixed point belongs to its own basin. This proves both order requirements.

On cyclic points $g$ takes $s$-cycles bijectively to $t$-cycles. Indeed $sg=gt$, $th=hs$, and the two round trips rotate the respective cycles by one step. In particular $g,h$ are mutually inverse on the fixed point sets. If $B$ is an $s$-basin, $h^{-1}(B)$ is exactly the corresponding $t$-basin. In one direction use $t^j h=h s^j$ and in the other use $t^{j+1}=h s^j g$ for sufficiently large $j$. Consequently $hag$ is the transfer just described. In the ordered case the fixed points order the blocks and are carried increasingly. Here $r$ is the number of cycles of $s$, which is less than $n$ unless $s$ is the identity. In that case finiteness makes $g,h$ mutually inverse permutations. All listed conjugations occur, and $\varphi_{0,0}$ gives the partial identity on $\{0\}$.

### Multiplication

The partial identity on $\{0\}$ is absorbing. Global conjugations simply relabel the appropriate end of a code. For two codes, intersect the target domain of the first with the source domain of the second in the middle copy of $S$.

Take the common labels. Form a bipartite graph on the two middle families of blocks with an edge for each nonempty overlap. An assignment is constant throughout a connected component, including the possibility of being undefined. If the unions on the two sides of a component differ, a point in the difference forces that entire component to be undefined. Retain only components for which the two unions agree, called clean components. Each contributes its common union as one new block. These conditions suffice by direct substitution. If no block or no label remains, the product is the partial identity on $\{0\}$.

Here is the order check for $PO_n$. List the points in the intersection of the two middle supports in increasing order. Each gives a pair of block indices, and both coordinates are nondecreasing. If both indices change between successive entries, the edges on opposite sides of that break have disjoint vertices, hence belong to separate components. If either stays constant the two edges are connected. Thus the clean unions are ordered. Between successive listed points of the same component there is a block containing both endpoints on at least one side. A common label between them belongs to that block by the order condition, and cleanliness puts it in the common union. This proves the condition on labels even when support points have been discarded.

Pull the surviving labels and the groups of constituent blocks back along the first code and push them forward along the second. On either end replace each group by the union of its transported blocks. In the middle, membership or relative position of a common label with respect to a clean union is the same on the two sides. A label in that union lies in a constituent block on each side, and a label outside it lies on the same side of every constituent in the ordered case. These facts persist under transport. The groups stay ordered since only the relative order of the surviving blocks matters. This yields valid configurations and the desired bijections. The assignments show that this code acts exactly as the composite. Deleting a label creates at most one extra block without a label. Dropping or merging blocks cannot increase the resulting rank. Thus the list is closed under products.

### Why every listed code occurs

Call a configuration anchored if every block has exactly one label and all labels belong to blocks. On it the projection sending each block to its label and undefined elsewhere is idempotent. Its two-sided fixed domain is exactly the configuration domain. Between two matched anchored configurations of the same rank let $g$ send each source block to the corresponding target label and $h$ each target block to the corresponding source label, undefined elsewhere. The products $gh,hg$ are the two projections and $\varphi_{g,h}$ gives the transfer. These maps respect order when required.

Given a code of rank $r<n$, refine each end to an anchored configuration with $r$ blocks as follows.

* Split each block containing $j>0$ labels into $j$ pieces, each containing one, using consecutive pieces in the order on the block for $PO_n$.
* Add one temporary label in each block without a label.
* Introduce a singleton block for each label outside all blocks.

The refinements match. In the ordered case the position rule on labels ensures the same order of the refined blocks, including the new singletons. The desired domain is the refined domain with the temporary labels forbidden as values, the new singleton blocks forced undefined and the pieces of each split block required to agree, including undefined assignments.

Each restriction is available separately as a partial identity on a subset of the refined domain. Transport that domain to a temporary anchored configuration $W$ of rank $r$, intersect with the domain of the projection of another anchored configuration $W'$, then transport back. The middle partial identity is $\varphi_{e',e'}$ for the projection $e'$ of $W'$. Use $r+1\le n$ positions, taking all uninvolved blocks singleton and leaving unused positions outside both supports.

1. To forbid a label, make its block two consecutive positions and move its anchor to the other position in $W'$. Only that old value is lost from the intersection.
2. To suppress a block, again use two positions and remove the nonanchor position in $W'$. Constancy on the original block forces it undefined. No value is lost.
3. To equate two adjacent blocks, use three consecutive positions with anchors at the two ends. Place the middle position in the first block of $W$ and the second block of $W'$. The intersection imposes exactly equality of the two assignments. In the unordered case any two blocks can be chosen.

Products of these partial identities impose all the restrictions on the original refined domain. Equating successive pieces suffices because the pieces of a given block are consecutive among the refined blocks. Apply the matched anchored transfer last. On the restricted domain it gives precisely the prescribed code.

### Uniqueness

For each block $H$ and label $a$ the partial constant with support $H$ and value $a$ is allowed, including in the ordered case. The minimal nonempty supports in the domain recover the blocks, the values recover the labels, and the images of these partial constants recover both bijections. A code acts on some nonempty map and its domain cannot contain the identity on $X$, which would force all labels present and every block singleton. Permutations are distinguished by their conjugation action on the singleton partial identities. This proves Theorem 1.

### Counting

Fix $k$ labels, $m$ blocks, $u$ labels outside all blocks and $j$ blocks meeting the labels. Set $d=m-j$ and $r=k+d$. The sums below run over $k,m\ge1$, $0\le u\le k$, $0\le j\le\min(m,k-u)$, with $j=0$ exactly when $k=u$, and $r<n$.

For $PO_n$ a configuration has a word of $u$ free labels and $m$ blocks, each block marked with the number of its labels. Matching means identical words. There are

$$
 W=\binom{m+u}{m}\binom mj\binom{k-u-1}{j-1}
$$

words, with the last factor interpreted as one when $j=k-u=0$. For each word the number of placements is

$$
 E=[z^n]\frac{z^r(1-z)^{j-u-1}}{(1-2z)^{m+k-u}}.
$$

Indeed each of the $m+u+1$ outside gaps gives $(1-z)^{-1}$ and each free label gives $z$. For a block with $a$ labels, choose $t\ge\max(1,a)$ points with $a$ of them marked and allow holes in the $t-1$ internal gaps. The sum of $\binom ta z^t/(1-z)^{t-1}$ is $z(1-z)/(1-2z)$ for $a=0$ and $z^a(1-z)^2/(1-2z)^{a+1}$ for $a>0$. Multiplying gives the formula. The order is $2+\sum WE^2$ and the number of idempotents is $2+\sum WE$.

For $PT_n$ write $S(b,c)$ for the Stirling number of the second kind and $(n)_k$ for a falling factorial. Put

$$
 D=\sum_{i=0}^d(-1)^i\binom di(m+1-i)^{n-k},\quad
 Y=\binom nk\binom ku S(k-u,j)\frac{D}{d!},\qquad
 Z=(n)_k D.
$$

Choose the labels, the free ones, and a partition of the others into $j$ blocks. Distribute the remaining points among these blocks, $d$ named additional blocks and the outside. Inclusion-exclusion forces every additional block nonempty. Forgetting their names gives $Y$ source configurations. For each source, inject its labels into $X$ and assign remaining points to blocks now named by the source, or to the outside. This gives $Z$ possible transfers. The order is $1+n!+\sum YZ$ and the number of idempotents is $2+\sum Y$. In both counts idempotent codes are exactly identity codes by uniqueness and the fact that an idempotent partial bijection fixes its whole domain.

## 2. Total nondecreasing maps

For $O_n$ no input position may be undefined. Instead use the alternating chain

$$
 L_n=1<1'<2<2'<\cdots<(n-1)'<n
$$

of points and cuts. A *skeleton* of rank $r$ is an alternating subset with $r$ points and $r-1$ cuts, starting and ending with points. A subset is *proper* if some skeleton of rank less than $n$ contains it. For $n=1$ the answer is the trivial monoid. Assume $n\ge2$.

**Theorem 2.** Take all order isomorphisms between proper subsets of $L_n$ preserving the two types, with ordinary partial composition. Identify two such maps on domains with at most one point if their restrictions to points agree. Leave all other maps distinct. Adjoining a new identity to this quotient gives $\operatorname{Inn}(O_n)$.

To see the action, denote the jumps of $a\in O_n$ by $J(a)=\{i':ia\ne(i+1)a\}$. Set

$$
 D(T)=\{a\in O_n:\operatorname{im}a\cup J(a)\subseteq T\}.
$$

An isomorphism $\sigma:T\to T'$ gives $\theta_\sigma:D(T)\to D(T')$ by moving the values and the jumps by $\sigma$. These data specify a unique nondecreasing map since the successive constant runs take the distinct values in increasing order. The inverse is induced by $\sigma^{-1}$. The composite is defined exactly when the first map carries all used points and cuts into the next domain. Hence

$$
 \theta_\sigma\theta_\tau=\theta_{\sigma\tau}.
$$

An idempotent $e$ corresponds to the skeleton $K(e)=\operatorname{im}e\cup J(e)$. Each interval cut out by the jumps contains its own fixed point. Conversely every skeleton gives the projection sending each interval to its point. The two equations defining $D_e$ require constancy on those intervals and values among their fixed points, respectively. Thus $D_e=D(K(e))$.

### Generators

Every isomorphism $\kappa:K\to K'$ between equal-rank skeletons gives a generator. Write $z_i,z_i'$ for their points in order. Send interval $i$ of $K$ to $z_i'$ by $g$, and interval $i$ of $K'$ to $z_i$ by $h$. Then $gh,hg$ are the projections. At $x$ in interval $i$ of $K'$ the value of $hag$ is $(z_i a)g$. This moves exactly the values and jumps in use.

Conversely set $s=gh$. If $s=1$ then $g=h=1$ by finiteness and monotonicity. Otherwise $e=s^n$ is a projection of rank less than $n$ since each orbit is monotone and stabilizes and the only increasing permutation is the identity. We have $es=se=e$, so $D_s=D_e$ by iteration one way and absorption the other. Put $f=heg$. Then $f^2=f$ and $g$ maps $Z=\operatorname{im}e$ increasingly and injectively onto $\operatorname{im} f$, since $zgh=z$ on $Z$ and $(zg)f=zg$. If $xf=z_i g$, then $xhe=z_i$ by that injectivity. For $a=eae$ this gives $x(hag)=(z_i a)g$. Thus every nonidentity generator is induced by an isomorphism of skeletons of rank less than $n$. Every product containing one of them is induced by an isomorphism between proper subsets.

### Deletion and extension

For each entry of a skeleton $K$ of rank $r<n$ one can delete just that entry from its partial identity. Choose two rank-$r$ skeletons $W,W'$ differing only in the entry at the specified position.

* For the $j$-th point use singleton intervals except for the $j$-th interval $\{j,\ldots,j+n-r\}$ and choose its point to be $j$ or $j+1$.
* For the $j$-th cut use points $1,\ldots,j,j+1+n-r,\ldots,n$ and choose that cut to be $j'$ or $(j+1)'$. The other cuts are forced.

Transport from $K$ to $W$, apply the partial identity of $W'$, and transport back. The composition rule gives precisely the required deletion. Products give partial identities of all proper subsets.

Now let $T\subseteq K$. Between successive entries of the same type in $T$ insert one entry of the opposite type from $K$. Add a point at each end occupied by a cut. For the empty set take just one point. The resulting skeleton inside $K$ has type sequence and selected positions determined solely by the type sequence of $T$. Doing the same for the target of any type-preserving isomorphism of proper subsets gives an extension between equal-rank skeletons of rank less than $n$. Restricting that extension by the partial identity of $T$ realizes the desired map.

### Equality and counting

If $T$ has no point its domain is empty. With one point the only allowed map is the corresponding constant. With at least two points, all constants at those points detect the point map. For each allowed cut use a map jumping there from one such value to a greater one. This detects exactly the cuts and their images. The new identity is distinct because only $D(L_n)$ contains the identity transformation of $X$. This proves the asserted equivalence and Theorem 2.

For a word with $k\ge2$ points and $m\ge0$ cuts let $p$ count the internal intervals between successive points that contain cuts. Choose those intervals, then distribute the cuts among them and the two end gaps, requiring at least one in each chosen interval. This gives $\binom{k-1}p\binom{m+1}{p+1}$ words. The alternating completion above has rank $\rho=k+m-p$. It is minimal since all indicated insertions are compulsory. Completing inside $L_n$ itself shows that properness is equivalent to $\rho\le n-1$.

Use the integer index of each letter. The initial index is at least one. A subsequent index increases by at least one except when a cut immediately follows a point, where the minimum increase is zero. Reserve one point at the end if the last letter is a cut. The total minimum used is $\rho$. The $n-\rho$ surplus distributes freely among the $k+m+1$ gaps, giving $\binom{n+p}{k+m}$ placements. Source and target may be placed independently. Thus the order is

$$
 2+n^2+\sum_{\substack{k\ge2,\ m\ge0,\ 0\le p\le\min(k-1,m)\\ k+m-p\le n-1}}
 \binom{k-1}p\binom{m+1}{p+1}\binom{n+p}{k+m}^{\!2}.
$$

For idempotents replace $n^2$ by $n$ and omit the square under the sum. The two other maps are the identity and the empty map. The properness condition already matters at $n=3$, where admitting all subsets gives 44 distinct maps instead of 36.

## 3. A faithful representation on rank-one maps

The recovery principle used for partial maps has a version independent of finiteness and order.

**Theorem 3.** Let $S$ be a monoid represented faithfully by partial transformations on any set, closed under restricting any member to each of its nonempty whole fibres. Let $R$ consist of the maps in $S$ with exactly one value and nonempty domain. Restricting graphs to $R\times R$ gives an isomorphism from $\operatorname{Inn}(S)$ onto the monoid of relations on $R$ generated by the restricted graphs of the $\varphi_{g,h}$.

Write a map $a$ as the union of its nonempty whole fibres, each viewed as a partial constant. Membership in $D_s$ is equivalent to membership of every such part in $D_s$. In fact $sa=a$ requires each fibre to be its own inverse image under $s$ and $as=a$ requires each value to be fixed by $s$.

For $a\in D_{gh}$ the label map $y\mapsto yg$ on its values is injective with inverse $h$ on the image. The part of $a$ at $y$ is carried by $\varphi_{g,h}$ to the whole part of $hag$ at $yg$. The new support is the inverse image of the old one under $h$. It is nonempty since for $xa=y$ one has $(xg)ha=y$. Every part of the output arises this way.

These properties persist under composition. If the composite is defined on each part, the first factor is defined on their union in $S$. Its output parts are exactly the transported parts, so the second factor is defined on the output. The same correspondence gives all final parts and determines their union. Conversely a composite defined on a map acts on all its parts in this way. The case of the empty map uses the empty family of parts. Restriction therefore detects the full domain and graph, respects products since rank one is preserved, and has precisely the claimed image. This is the argument formalized in [ChainAnswer.lean](../../lean/ChainAnswer.lean). Both $PT_n$ and $PO_n$ satisfy the fibre hypothesis. The proof for total maps in Section 2 uses different data.

### Increasing partial injections

For comparison take $POI_n$, the increasing partial injections. This is an instance of the inverse-semigroup construction discussed in [Section 3 of the question paper](https://arxiv.org/pdf/2605.00041v1). Indeed $D_{gh}$ consists of maps with both domain and image in the fixed points $F$ of $gh$. The domain assertion uses injectivity of $a$ in $(xgh)a=xa$ and the converse uses injectivity of $gh$ to exclude new preimages of points in $F$. With $u=g|_F$ the action is $a\mapsto u^{-1}au$ on exactly that domain. Conversely each $u$ occurs by taking $g=u,h=u^{-1}$. Composition gives the conjugation for the partial composite since both domain and image must survive both steps. Singleton partial identities recover $u$ faithfully. Thus the monoid is $POI_n$ itself, with order $\sum_j\binom nj^2=\binom{2n}n$ and $2^n$ idempotents.
