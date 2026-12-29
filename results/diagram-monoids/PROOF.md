# Partial inner maps of diagram monoids

[Problem 7.6](https://arxiv.org/pdf/2605.00041v1#page=24) asks for the partial inner automorphism monoid of partitions and other diagram families. We describe each map by two actions on half-diagrams, give their product and determine exactly which changes of labels leave the map unchanged. For diagrams counting loops a further reduction identifies the entire partial inner monoid with that of a finite quotient when there are finitely many shapes.

For a monoid $M$ let $D(s)=\{x:sx=x=xs\}$. We use the generators of [Araújo et al., Theorem 3.2 and Definition 3.8](https://arxiv.org/pdf/2605.00041v1#page=4),

$$
\phi_{g,h}:D(gh)\to D(hg),\qquad x\mapsto hxg.
$$

Write $\operatorname{Inn}(M)$ for the monoid they generate. We give products in application order, so $A$ then $B$ represents $B\circ A$ in function notation. To use right-to-left multiplication, reverse the two factors in our product rule. Equivalently taking inverse partial maps identifies the two conventions. The empty product is the total identity.

## 1. Parameters and multiplication

Let $S$ be a monoid of shapes, with an involution satisfying

$$
(ab)^*=b^*a^*,\qquad aa^*a=a .
$$

Take $M=S$ in the ordinary case. More generally assume a homomorphism $\pi:M\to S$, a depth $d:M\to\mathbb N_0$ and a cost $\tau:S^2\to\mathbb N_0$ with

$$
d(xy)=d(x)+d(y)+\tau(\pi x,\pi y).
$$

Shape and depth determine the element, and every shape is available at every realised depth. This implies surjectivity. Ordinary shapes have $\pi=\mathrm{id}$ and $d=\tau=0$. A loop-counting example is given in §5.

A side of a diagram carries a right ideal $U\subseteq S$, possibly empty, and a multiplier $u\in S$ with a left inverse on $U$, meaning some $\bar u$ satisfies $\bar u u a=a$ for all $a\in U$. A pair of sides $(U,u;V,v)$ acts by

$$
a\in U,\quad a^*\in V
\quad\longmapsto\quad u a v^* .
$$

Here $a$ is the input shape and the output retains the depth. The inverse witnesses are auxiliary.

For the elementary map $\phi_{g,h}$ put $s=gh$. Its two sides are

$$
\begin{aligned}
U&=\{a:\pi(s)a=a,\ d(s)+\tau(\pi s,a)=0\},& u&=\pi h,\\
V&=\{b:b^*\pi(s)=b^*,\ d(s)+\tau(b^*,\pi s)=0\},& v&=(\pi g)^* .
\end{aligned}
$$

Indeed $a\in U$ says exactly that $sx=x$ for a lift $x$ of $a$, independently of depth. Likewise $a^*\in V$ tests $xs=x$. Multiplying a fixed element on the free side shows these sets are right ideals, using reflection for $V$. The inverse witnesses are $\pi g$ and $(\pi h)^*$ respectively. On this domain $g(hxg)h=x$. Depth can only increase under multiplication on either side, so $d(hxg)=d(x)$. This also explains why an elementary map with $d(s)>0$ has empty domain.

The identity uses $S,1$ on each side. To apply $(U,u)$ followed by $(U',u')$ on the top use

$$
\big(U\cap\{a:ua\in U'\},\ u'u\big),
$$

and use the same rule independently on the bottom. The new inverse witness is $\bar u\bar u'$. To see the independence, on the first domain $uav^*\in U'$ iff $ua\in U'$. One direction uses right multiplication by $v^*$ and the other uses right multiplication by $\bar v^*$, since $\bar v v a^*=a^*$. Reflect for the other side.

**Names for all maps.** Use arbitrary $p,q\in M$ and any finite list of triples $(i,j,t)$ of elements of $M$. For each triple multiply the pairs just described for $\phi_{j,i}$, $\phi_{t,1}$ and $\phi_{i,j}$ in that order. Finish with the pair for $\phi_{q,p}$. All these parameters are allowed. By the [restriction calculation](ALGORITHM.md#1-a-list-of-tests) this names every element. Thus the product rule can be used either on the sides or directly on the parameter lists. No test of generation inside a monoid of partial permutations is needed.

## 2. The equality rule

Call $e$ a projection if $e=e^*=e^2$. At each projection put

$$
H_e=\{a:a^*a=e\},\qquad G_e=\{z:z^*z=zz^*=e\}.
$$

The second set is a group under multiplication, with identity $e$ and inverse $z^*$. It acts freely on $H_e$ on the right, as one sees by multiplying by $a^*$ on the left. For each pair of sides form the rectangle

$$
(U\cap H_e)\times(V\cap H_e).
$$

**Theorem.** Two names determine the same partial inner map if and only if the following conditions hold at every projection.

1. The rectangles are equal as sets of pairs. When a rectangle is empty, neither of its two individual factors needs to be recovered.
2. At every nonempty rectangle there is one $z_e\in Z(G_e)$ such that for all its pairs $(a,b)$,

$$
u'a=(ua)z_e,\qquad v'b=(vb)z_e ,
$$

where primes denote the second name. The same $z_e$ works on both sides of the whole rectangle.

It suffices to use any set of projections at which the products $ab^*$, with $a,b\in H_e$, cover $S$. In particular for each $x$ it is enough to have a connector $t$ with $tt^*=x^*x$ and $t^*t$ chosen. Use $(a,b)=(xt,t)$. With all projections one can take $a=x,\ b=x^*x$.

**Proof.** Each $a\in H_e$ satisfies $ae=a$. If $c=ua$ on an allowed side then $a=\bar u c$, so $c(a^*a)=c$ and $a(c^*c)=a$. Taking the involution of the latter identity and using the former gives $c^*c=c^*c\,a^*a=a^*a$. Thus images stay in the same $H_e$.

For $a,b\in H_e$, the shape $ab^*$ is allowed exactly when $(a,b)$ lies in the rectangle. This uses the right ideals in one direction and $(ab^*)b=a$, $(ba^*)a=b$ in the other. Its output is $(ua)(vb)^*$. The lift to all realised depths is faithful. Consequently equality of maps forces equality of rectangles.

For four frames $a,b,c,d\in H_e$, suppose $ab^*=cd^*$. Multiplying on the right by $d$ gives $c=a(b^*d)$, so $a^*c=b^*d=z$. Reflection also gives $d=bz$. Interchanging the pairs gives $a=cz^*$, $b=dz^*$. These identities imply $z^*z=zz^*=e$ by multiplying by $c^*$ and $a^*$ respectively. Conversely such a simultaneous right multiplication preserves the product.

Apply this calculation to the two outputs at a fixed pair. Holding the second entry fixed determines the same $z$ for every first entry. Holding the first fixed then gives this $z$ everywhere. For $k\in G_e$ the entry $ak$ stays in the allowed top factor. Computing $u'(ak)$ in two ways gives $(ua)zk=(ua)kz$, hence $zk=kz$ by freeness. This proves necessity. The converse follows from cancellation of $zz^*=e$ in each output and coverage by the chosen frames. $\square$

**A stronger test across ranks.** Global equality forces each $z=z_e$ above to satisfy

$$
z t z^*=e t e\qquad(t\in S).
$$

Indeed fix any allowed pair $(a,b)$ there and put $p=ua$, $q=vb$. The shape $atb^*$ is allowed by the right ideals on the two sides, for every $t$. Equality of outputs gives $ptq^*=pztz^*q^*$. Multiply on the left by $p^*$ and on the right by $q$, using $p^*p=q^*q=e$. For $z\in G_e$ the displayed test is equivalent to commuting with every element of $eSe$. Thus in condition 2 one can use $G_e\cap Z(eSe)$ instead of $Z(G_e)$. The stronger condition is necessary by the argument just given and suffices by the original theorem.

Combining §§1–2 gives a monoid isomorphism from the named pairs modulo this equality to $\operatorname{Inn}(M)$. For finite $S$ with projection set $P$, it also gives the bound

$$
|\operatorname{Inn}(M)|\le |S|^2\,4^{|P|}.
$$

Indeed $a\in U$ iff $aa^*\in U$, using $aa^*a=a$. Each ideal therefore needs only a subset of $P$. The inverse witnesses do not affect decoding.

## 3. Partitions and stacking

Take a set $X$. A partition of two copies of $X$ is an equivalence relation on their disjoint union. Multiply by identifying the bottom of the first partition with the top of the next, taking connectivity, and keeping the two exterior rows. Reflect in the horizontal axis for $*$.

Here is a representation that proves the shape axioms directly. Regard a partition as the relation between binary colourings of the two rows whose combined colouring is constant on each block. Equal colours at two positions for every allowed colouring recover the equivalence relation, since a single block may be coloured separately. More precisely the resulting relations are exactly those closed under complement and arbitrary unions of combined colourings, including the empty union. For the reverse direction, a block of the always-agree relation is the complement of the union of all allowed sets missing a given position in that block. Complements ensure that disagreement can be oriented either way. Every union of blocks is therefore allowed.

Relational composition asks for an intermediate colouring consistent with both factors. This is precisely stacking, since exterior colours extend across the middle iff they agree on connected positions. Components wholly inside the middle can be coloured arbitrarily. Reflection is relational converse. If $(p,q),(r,q),(r,s)$ are allowed, so is $(p,s)$, since the two colours on each block meeting both rows are forced along this chain. This gives $AA^*A\subseteq A$, and the other inclusion follows by retracing each edge. In particular the calculation applies to the full partition monoid, including an empty or infinite base. Every submonoid closed under reflection inherits the same identities.

**Rigidity for partitions.** At any projection $e$ of the full partition monoid, the only $z\in G_e$ passing the stronger test is $e$. In fact we need only the test diagrams $t_j$ with one propagating block $\{j,j'\}$ and all other blocks singletons. Thus equality of partial maps requires and suffices for equal rectangles with exact equality of both frame actions on every nonempty rectangle.

To prove this, write $x\,z\,y$ for an admitted pair of colourings. Since $zz^*=z^*z=e$, both $x\,e\,x$ and $y\,e\,y$ hold. All same-row identifications of $e$ are therefore respected. Now suppose $i$ above is identified with $j'$ below in $e$. Put $c$ equal to the constant colouring of value $y(j)$. The path

$$
x\ \mathrel{z}\ y\ \mathrel{t_j}\ c\ \mathrel{z^*}\ c
$$

gives $x\mathrel{e}a\mathrel{t_j}b\mathrel{e}c$ for some $a,b$ by the test at $t_j$. Since $e=e^*$ this implies $x(i)=a(j)=b(j)=c(i)=y(j)$. Thus $z\subseteq e$ as relations. Conversely $x\,e\,y$ gives $x\,z\,w$ and $y\,z\,w$ for some $w$. Then $w\,e\,y$, so $x\,z\,y$ by $ze=z$. This proves equality. The same proof works for reflection-closed submonoids containing the test diagrams.

## 4. Reading the finite diagrams

For ordinary partitions a projection has identical upper and lower patterns. A pattern is a partition of one row with the blocks reaching the opposite row marked. In $xx^*$ the marked upper blocks of $x$ are joined to their own copies. All unmarked upper blocks remain separate from the other row. This describes all projections, by $e=ee^*$. Rank is the number of marked blocks. These half-diagrams and the permutation of the marked blocks are classical coordinates, see [FitzGerald and Lau, Lemmas 2.1–2.2 and §4](https://doi.org/10.1017/S0004972710001851).

Fix one reference projection $e$ at each feasible rank $r$. A frame in $H_e$ joins its upper marked blocks to the reference lower ones. Given $x$, use a connector from its lower pattern to the reference pattern of that rank. Arbitrary bijections of marks are possible for the full partition, Brauer and partial Brauer monoids. For Brauer diagrams the marked blocks are singletons and the unmarked ones are pairs. Partial Brauer also permits unmarked singletons. In each case joining the indicated halves preserves the block sizes. Thus $G_e$ is the full symmetric group on $r$ letters. For a single rectangle the only nontrivial central ambiguity is at rank two, where both labels can be interchanged simultaneously. For $r\ge3$, commuting with every transposition requires fixing every two-element subset, hence every letter.

For full partitions and partial Brauer, the rank-one tests of §3 detect even this exchange when comparing the whole maps. For Brauer without singletons the ambiguity can actually occur. In degree two the transposition acts by conjugation trivially on both permutations and on the unique diagram of rank zero. It interchanges the two labels on both sides at rank two.

For planar partitions, Jones and Motzkin diagrams the marks in a half of an existing diagram are exposed to the gluing boundary and have a definite order. Cut the diagram separating its two rows, representing each propagating block by one boundary point. Equivalently, draw each noncrossing half in a strip and extend every marked block to the free edge. No marked block can lie under an arch of another block, since it must reach the opposite row. The extensions therefore meet the edge in the order of the marks. Two such halves of the same rank glue in that order, and any other matching crosses. This supplies the connectors and gives $G_e=\{e\}$. Jones uses planar perfect matchings and Motzkin planar partial matchings. In all the listed families, closure under multiplication follows by concatenating the drawings, with paths in matching diagrams having at most two exterior ends. Reflection preserves the restrictions.

We use Jones for the ordinary planar matching monoid, also called the Temperley–Lieb monoid with closed circles discarded. We treat recorded circles in §5. We do not identify twists just because their underlying monoids are isomorphic, a distinction illustrated by [Dolinka et al., §§3 and 5](https://arxiv.org/html/1507.04838v3#S3).

The problem also uses the name “Martin” without giving a definition there. Two explicit additional classes fit the theorem.

* In [modular or tonal partitions](https://arxiv.org/pdf/1503.06718v2#page=28), each block has upper minus lower size divisible by a fixed positive integer. Reflection negates this difference. In a stack, summing the differences over a component cancels all middle points. This gives closure.
* In [ramified partitions](https://arxiv.org/pdf/math/0206148v1#page=3), take a tuple indexed by a finite poset with the prescribed refinement inequalities. Embed it on the disjoint union of copies of the base, with no inter-copy connections. Multiplication is coordinatewise. Coarsening either factor only adds connections in the product, so the inequalities persist. Reflection preserves them as well.

For these restrictions one may simply use all projections and the actual local groups. We make no identification of the unspecified name with either construction.

## 5. Recorded loops and the zero quotient

Let $S$ now be any monoid and let $\tau:S^2\to\mathbb N_0$ vanish when either input is $1$. Assume

$$
\tau(a,b)+\tau(ab,c)=\tau(b,c)+\tau(a,bc).
$$

The twisted monoid $T$ has elements $(i,a)\in\mathbb N_0\times S$ and product

$$
(i,a)(j,b)=(i+j+\tau(a,b),ab).
$$

All elements of positive depth form an ideal. Its Rees quotient $Q$ consists of a copy of $S$ and a fresh absorbing zero $\bot$. Multiply $a,b$ to $ab$ if $\tau(a,b)=0$ and to $\bot$ otherwise. Even if $S$ has a zero, its copy is distinct from $\bot$.

**Theorem.** There is an isomorphism $\operatorname{Inn}(T)\cong\operatorname{Inn}(Q)$ without any involution assumption on $S$.

**Proof.** For a relation $F$ on shapes, let its lift act by $F$ at each fixed depth, and let its extension to $Q$ be $F$ together with the single edge $(\bot,\bot)$. Both operations are injective and preserve identity and composition.

Each generator on $T$ is such a lift by the fixing and depth calculations of §1, which for this assertion only use multiplication and nonnegativity. Its extension on $Q$ is precisely the generator using the quotient images of the same pair. Indeed the quotient map preserves the equations. Conversely a nonzero input satisfying the fixing equations in $Q$ satisfies them already at depth zero in $T$, since the fibre over any nonzero element is a singleton. Its output is again at depth zero by reversibility. The new zero is always fixed and no other input can map to it, by the inverse formula. All pairs of elements of $Q$ lift. Therefore the same shape relations occur on both sides for arbitrary products. The two faithful operations give the asserted isomorphism. $\square$

In particular the empty map on $T$, which occurs by taking a parameter of positive depth, corresponds to the partial identity on $\{\bot\}$. For finite $S$, a proposed lift is recognised by the test in [§2 of the algorithm](ALGORITHM.md#2-a-finite-membership-test) on just $|S|+1$ elements. If $S$ admits reflection, §§1–2 also supply the separate half-diagram coordinates for $T$.

For finite diagrams take $\tau$ to count connected components meeting only the middle row. The identity creates none. In a stack of three diagrams, either bracketing counts each component avoiding both exterior rows once. Those already internal to the first multiplication are counted then, and contracting its remaining connections preserves the other components for the second count. This proves the cocycle identity.

For Jones shapes this twist is the Kauffman monoid $K_n$. Its zero quotient is exactly the monoid $N_n$ of [Lau and FitzGerald, Theorem 2.1 and §5](https://doi.org/10.1080/00927870600651414), where creating a circle annihilates a product. Thus

$$
\operatorname{Inn}(K_n)\cong\operatorname{Inn}(N_n).
$$

The finite quotient itself is classical. For partitions the same construction appears as the 0-twisted monoid in [East and Ruškuc, §2.4](https://arxiv.org/pdf/2010.04392#page=9). Discarding circles instead gives a different operation. Already at degree three the [direct check](verify.py) finds six partial inner maps with the zero rule and eighteen for ordinary Jones shapes.
