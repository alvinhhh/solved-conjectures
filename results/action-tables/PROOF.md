# Partial inner automorphisms of a finite group action

[Question and verification](README.md) · [Lean theorem](../../lean/ActionInner.lean) · [Finite checks](verify.py)

Let a group $G$ act on the left on a finite set $X$ of size $n$. Write $M=\operatorname{End}_G(X)$ for the monoid of equivariant transformations. Composition of transformations is right to left. We give a finite table presentation of $\operatorname{Inn}(M)$ for any such action, answering [Araújo, Bentz, Kinyon, Konieczny, Malheiro and Mercier, Problem 7.7](https://arxiv.org/pdf/2605.00041v1#page=24). In particular the group can be nonabelian.

**Theorem.** Use two copies of $X$ as positions, one for an input and one for an output. Each position takes a value in $X$. A table records, for each ordered pair of positions, which ordered pairs of values are possible. The following three rules give a monoid isomorphic to $\operatorname{Inn}(M)$.

1. Take the generator tables defined below from the action.
2. Multiply tables by joining at a common layer, applying the local deletion rule below and retaining the two outside layers.
3. Close under this product, identifying tables by entrywise equality.

Each table uses at most $4n^4$ bits. A generator table, a product, or an equality test can be computed in polynomial time from the action and the specified data. The number of different generators or products need not be polynomial. We may always use the finite permutation image of $G$.

## Why the representation matters

In [§6, Theorem 6.8 and its proof](https://arxiv.org/pdf/2605.00041v1#page=19), the description of a partial map by a pair of bijections need not be unique. Take the regular action of $C_2$ on two points. The only equivariant transformations are the identity and the transposition $\sigma$. The two pairs $(1,1)$ and $(\sigma,\sigma)$ both produce the identity on $M$, since $\sigma t\sigma=t$ for every $t\in M$. The fixed subset in both cases is $X$ and the component partition is discrete. Yet the induced bijections of points and singleton blocks are both identities in the first description and both swaps in the second. All points occur and are separated by the identity transformation. Recovering the point bijection from values of the partial map would require knowing which input block corresponds to each output block.

The tables identify these two representations automatically. We replace the parametrization in §6, including its uniqueness test. We make no assertion that its original stabilizer formulas carry over unchanged.

## Local deletion

For a finite set $I$ of positions, write $R_{ij}\subseteq X^2$ for the allowed pairs at positions $i,j$. Include the diagonal positions $i=j$. A solution is an assignment $z:I\to X$ with $(z_i,z_j)\in R_{ij}$ for every $i,j$.

First impose equality at repeated positions and require every constraint in both directions, taking the converse when reversing a pair. Then repeatedly perform the following simultaneous deletion until no entry changes. Keep $(a,b)\in R_{ij}$ exactly if for every $k\in I$ some $c\in X$ satisfies

$$
(a,c)\in R_{ik},\qquad (c,b)\in R_{kj}.
$$

Call this operation through stabilization **normalization**. Each strict sweep removes an entry and none removes a solution. The test is the classical path consistency procedure. We give the specific extension argument needed here. For the general background on minimal binary networks see [van Beek and Dechter, 1995](https://cse.unl.edu/~choueiry/Documents/vanBeek-Dechter-jacm95.pdf).

Use the ternary operation $m(a,b,c)$ that returns $b$ if $b=c$ and $a$ otherwise. Call a binary relation closed when applying $m$ coordinatewise to any three of its pairs gives another pair in the relation. Equality, the unrestricted relation and any partial bijection are closed. For the last assertion the second and third first-coordinates coincide exactly when their corresponding second-coordinates coincide. Intersections and converses preserve closure. Each sweep also preserves it, since the three witnesses at any intermediate position combine by $m$ to give a witness for the new pair.

**Extension lemma.** For closed constraints, every surviving pair occurs in a solution. More generally any consistent assignment on a nonempty subset of positions extends to a solution.

Take the stabilized table and a consistent assignment $v$ on nonempty $S$. To add position $k$, each $i\in S$ permits the set $B_i$ of values $b$ for which $(v_i,b)\in R_{ik}$. These sets intersect in pairs, including each with itself, by the test through $k$. If some $B_i$ is a singleton, its value works for all. Otherwise pick a value $b$ from any one of the sets. At each $i\in S$ the test through $i$ applied to the pair witnessing this choice supplies some $(a,b)\in R_{ik}$. Choose distinct $c,d\in B_i$. Applying $m$ to

$$
(a,b),\quad (v_i,c),\quad (v_i,d)
$$

gives $(v_i,b)$. Thus $b$ works everywhere. It is allowed at $(k,k)$ by testing a pair ending in $b$ through $k$ and using diagonal equality. Add positions one at a time. A surviving pair itself is consistent on its one or two positions by symmetry and the same diagonal argument. This proves the lemma.

Consequently a normalized table is exactly the family of binary projections of its solutions. It is canonical. If we retain only a nonempty subset of positions, the restricted table describes precisely the restrictions of solutions, by the extension lemma. In our construction $X=\varnothing$ gives just one empty assignment, one table and the trivial monoid.

## Generators from the action

Choose two equivariant functions $g,h:X\to X$. To list such a function, independently choose for each orbit representative $i$ an image fixed by the stabilizer $G_i$. Sending $u i$ to $u$ times this image is well-defined and lists every possibility.

Write $x_i$ for the input values and $y_j$ for the output values. On each layer impose equivariance, so $x_{u i}=u x_i$ and $y_{u i}=u y_i$ for $u\in G$. Across the layers use the constraints

$$
i=g(j)\ \text{or}\ j=h(i)
\quad\Longrightarrow\quad
y_j=h(x_i)\ \text{and}\ x_i=g(y_j).
$$

Each individual equivariance condition is a permutation constraint. At a fixed pair of positions their intersection may be partial or empty. Every imposed cross-layer relation is a partial bijection because it specifies a value in both directions. Normalize these constraints to get the generator table.

To check the interpretation, the partial map of [Definition 3.8 and §3](https://arxiv.org/pdf/2605.00041v1#page=5) has graph

$$
ghx=x=xgh,\qquad y=hxg,\qquad x,y\in M .
$$

The cross constraints with $i=g(j)$ give $y=hxg$. Those with $j=h(i)$ give $x_i=g(y_{h(i)})=gh(x_i)$, and also $x_i=g(y_{h(i)})=x_{g(h(i))}$ using the first family. Conversely the graph equations give $y_j=h(x_i)$ whenever $i=g(j)$, and also when $j=h(i)$ by $xgh=x$. Applying $g$ gives the other equation by $ghx=x$. Thus the solutions of the table coincide with the exact graph. The input layer alone describes its domain, and the output layer alone its range.

## Products and classification

To apply $T$ and then $U$, put their tables on layers $(0,1)$ and $(1,2)$ respectively, intersecting constraints on the middle layer. Leave the remaining pairs unrestricted. Normalize and retain layers $(0,2)$. The extension lemma shows that an outside pair of functions $(x,z)$ satisfies the result precisely when some entire middle function $y$ makes $(x,y)$ satisfy $T$ and $(y,z)$ satisfy $U$. All three functions are equivariant. Every entry in the resulting table still occurs in a solution, so this product is canonical.

The [Lean graph convention](../../lean/InnerDefs.lean) writes multiplication in application order. Thus the operation just described, written $\operatorname{product}(T,U)$ in Lean, represents $U\circ T$. For the right-to-left convention in §6, define $U\cdot T=\operatorname{product}(T,U)$.

Every generator is represented, including the identity from $g=h=1$. The inverse of a generator comes from swapping $g,h$, equivalently by interchanging the two layers. Every product is represented by the preceding rule. Conversely the construction starts only with these generators and introduces only products. Two generated tables represent the same partial map precisely when their solution sets agree, hence precisely when they are entrywise equal. This proves the claimed isomorphism and gives an exact finite procedure for listing the monoid.

For a size bound, a product has $3n$ positions during normalization and at most $9n^4$ entries. A direct sweep tests at most $3n$ intermediate positions and $n$ values for each entry. This gives a crude $O(n^{10})$ bound for multiplication when $n\ge1$. Equivariance constraints need only the supplied generating permutations and their inverses, since they then hold for the group they generate. None of these operations enumerates all possible input transformations.
