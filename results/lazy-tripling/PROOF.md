# Lazy burning under two tripling constructions

[Question and verification](README.md)

Let $H$ be a nonempty finite Steiner triple system. Denote the third point on a pair by $x*y$ and put $x*x=x$. A set is closed if it is closed under this operation. Its rank is the minimum size of a generating subset. Write $r(H)$ for the rank of the whole system. A set of initially burned points eventually burns exactly its closure, since a block with two burned points burns its third. Thus $r(H)=b_L(H)$. The system is nondegenerate if every maximal proper closed subset has rank $r(H)-1$.

## Results

For $c\in\mathbb F_3$ put $T_c(H)=H\times\mathbb F_3$ with operation

$$
 (x,i)\circ(y,j)=
 \begin{cases}
 (x,-i-j) & x=y,\\
 (x*y,c-i-j) & x\ne y.
 \end{cases}
$$

* **Bose tripling.** The rank of $T_1(H)$ exceeds $r(H)$ exactly when $|H|\in\{1,3\}$. Both exceptions are affine.
* **Direct-product tripling.** For every $m\ge3$, the system $S_m=T_1(\mathrm{AG}(m,3))$ is nondegenerate and non-affine, of order $3^{m+1}$ and rank $m+1$. Its product $T_0(S_m)$ has rank $m+2$.
* **Least order.** Among nondegenerate non-affine systems with an increase under $T_0$, the minimum order is 81. The final section proves this supplementary assertion on paper.

The same-fibre triples are the three different labels over a point. A nonvertical block projects to a block and has label sum $c$. This specifies exactly one block through each distinct pair, equivalently the operation is commutative, idempotent and satisfies $a\circ(a\circ b)=b$. For $c=1$ the possible label multisets are exactly $\{i,i,i+1\}$, which gives the Bose construction on the Steiner quasigroup. For $c=0$ this is the ordinary quasigroup product with the three-point system.

## What lifts of a generating set can generate

The projection $T_c(H)\to H$ preserves the operation. Let $K$ be a closed subset projecting onto $H$. In each fibre $K$ contains either one point or all three. If the fibre over $x$ is full, take any $z$ and a point of $K$ over $x*z$. Multiplication by this point bijects the fibre over $x$ with the fibre over $z$ and maps $K$ into itself. Thus $K$ is full or the graph of a function $s:H\to\mathbb F_3$ satisfying

$$
 s(x)+s(y)+s(z)=c\qquad\text{on every block } \{x,y,z\}.
$$

Every such graph is closed. This argument works also after restricting to a nonempty closed subset of the base.

A surjective homomorphism sends a generating set to a generating set. Lifting one point above each member of a generating set of $H$ gives a closed span projecting onto $H$. If that span is proper, adjoining one more point over any already represented point forces a full fibre. Consequently

$$
 r(H)\le r(T_c(H))\le r(H)+1.
$$

## The obstruction for Bose tripling

Suppose $s$ has block sums one. Write $n_i=|s^{-1}(i)|$. Whenever $n_i>0$, fix a point $p$ of label $i$. The involution $q\mapsto p*q$ exchanges the other points of label $i$ with all points of label $i+1$. Indeed $1-2i=i+1$ and $1-i-(i+1)=i$ in $\mathbb F_3$. Hence

$$
 n_i>0\quad\Longrightarrow\quad n_{i+1}=n_i-1 .
$$

All three counts cannot be positive, since the three equalities would sum to a contradiction. Start just after a zero around the cycle at the beginning of a positive run. There is only one such run, and it has length one or two. Its positive counts are $1$ or $2,1$. Hence $|H|$ is 1 or 3.

For $|H|>3$ there is therefore no proper closed span of lifts of a generating set. This proves $r(T_1(H))=r(H)$. A one-point system becomes a block, changing rank from one to two. A block becomes a nine-point system, which needs at least three generators since two points generate only their block. The upper bound gives three. This proves both directions, without any nondegeneracy hypothesis.

## An infinite family for the direct product

In $V=\mathrm{AG}(m,3)$ the operation is $x*y=-x-y$. Its nonempty closed subsets are exactly the affine subspaces. Translating a closed subset by one of its points leaves a closed set containing zero, hence closed under negation and addition. Conversely affine subspaces are closed. Rank is therefore affine dimension plus one.

Take $m\ge3$. The Bose result gives $r(S_m)=m+1$. Its order is $3^{m+1}$, whereas an affine system of that order has rank $m+2$. To check nondegeneracy, let $K$ be a maximal proper closed subset of $S_m$. It cannot project onto $V$ by the obstruction just proved. Its projection $U$ is closed and the full preimage of $U$ is proper, so maximality gives $K=U\times\mathbb F_3$. The same argument forces $U$ to be maximal proper in $V$, hence an affine hyperplane. As $|U|=3^{m-1}>3$, its Bose tripling has rank $m$. This accounts for every maximal proper subsystem.

Finally the map

$$
 T_0(S_m)\longrightarrow\mathrm{AG}(m+1,3),\qquad
 ((x,i),j)\longmapsto(x,j)
$$

is a surjective homomorphism. Its target has rank $m+2$, attaining the upper bound for the product. For $m=3$ the starting system has 81 points and the product has 243.

## A criterion for the product and the smallest example

This section is a written supplement. Let $d=r(H)$. Then

$$
 r(T_0(H))=d+1
 \quad\Longleftrightarrow\quad
 H\ \text{maps homomorphically onto }\mathrm{AG}(d-1,3).
$$

In the reverse direction take the given quotient together with the new label coordinate to obtain a quotient of rank $d+1$. In the forward direction fix generators $x_1,\ldots,x_d$. For every assignment of labels their lifts have proper span. The graph description above supplies a homomorphism $H\to\mathrm{AG}(1,3)$ with exactly those labels on the generators. Taking the $d-1$ assignments which are one at $x_j$ and zero elsewhere, $2\le j\le d$, gives a map whose image contains zero and the standard basis. It is onto. For $d=1$ the target is a point.

Suppose now that $H$ is nondegenerate and non-affine, with an increase. All fibres of the quotient have the same size $f$. Indeed, to go from the fibre over $y$ to that over $z$, multiply by any point over $y*z$. This involution exchanges the two fibres. Each fibre is closed, so $f$ is one or at least three. Size one would make the quotient an isomorphism.

Rank at most two would make $H$ a point or a block. If $d=3$, the preimage of a line in the affine plane is a proper closed set of size $3f$. It is contained in a maximal proper closed set of rank two, and such a set has only three points. This would force $f=1$. Therefore $d\ge4$ and $|H|=f\,3^{d-1}\ge81$. The example $S_3$ attains equality.
