# A collapse bound from the faces of a matching polytope

Let $H$ be a finite loopless graph, allowing parallel edges with distinct names. Write $X_k(H)$ for the simplicial complex of its edge sets containing no matching of size $k$. Equivalently $X_k(H)=I_k(L(H))$. An elementary $d$-collapse chooses a face of size at most $d$ contained in a unique maximal face, and removes it and all its cofaces. We allow the empty face and end at the void complex. The least possible $d$ is $C$.

**Theorem.** For $k\ge2$,
$$
                C(X_k(H))\le 3k-3 .
$$
For bipartite $H$ the bound is $2k-2$. Both constants are attained, on $K_{2k}$ and $K_{k,k}$ respectively.

[Holmsen and Lee, Theorem 1.1](https://arxiv.org/pdf/2003.11270#page=2) obtained these numerical bounds for the Leray number. The bipartite collapsibility bound follows already from [Aharoni, Holzman and Jiang, proof of Theorem 1.7](https://arxiv.org/pdf/1805.09732#page=8) since the fractional and integral matching numbers agree on bipartite graphs. Their weighted optimization approach concerns fractional matchings. Below we work with the convex hull of integral matchings of a specified size and account for the tight odd-set equations.

## 1. A collapse lemma

Let $\mathcal A$ be a nonempty family of nonempty subsets covering a finite ground set $E$ of size $N$. Let $X$ be the family of sets containing none of them. Put
$$
        P=\operatorname{conv}\{p_A:A\in\mathcal A\},\qquad p_A=\mathbf 1_A.
$$
Call a face of $P$ full-support if it contains a point positive in every coordinate. Include $P$ itself. Let $d_*$ be the minimum dimension of a full-support face. Then
$$
                            C(X)\le N-1-d_* .                    \tag{1}
$$

**Proof.** For thresholds $\delta_i\in(1,2)$ and each $S\subseteq E$, impose
$$
        p_A\cdot y\le-1\quad(A\in\mathcal A),\qquad
        y_i\ge\delta_i\quad(i\in S).
$$
This is feasible exactly for $S\in X$. Indeed, a forbidden set contained in $S$ gives a contradiction. Otherwise set all entries on $S$ to $3$ and the remaining entries to $-4N$. This gives strict feasibility uniformly for all thresholds.

For each feasible $S$ maximize
$$
                       f(y)=-\sum_{i\in E}\exp(-y_i).
$$
There is a unique maximizer $y(S)$. The upper contour at the strict test point bounds every coordinate below. The inequalities for the sets covering $E$ now bound each coordinate above. This gives a compact search region, and strict concavity gives uniqueness. The maximizer is continuous in the thresholds. Indeed, for convergent thresholds every subsequential limit is feasible at the limit. Every feasible comparison point at the limit can be moved arbitrarily little towards the strict test point to remain feasible eventually. Continuity of $f$ therefore makes every subsequential limit optimal, proving the assertion by uniqueness and the uniform bounds.

Choose the thresholds to meet the following two conditions.

1. For every $S\in X$ and $i\notin S$, we have $y_i(S)\ne\delta_i$. Each excluded equality defines a relatively closed set of empty interior in the open box, by continuity and the independence of $y(S)$ from the unused threshold.
2. For any simultaneous equations $p_A\cdot y=-1$ on a subfamily and $y_i=\delta_i$ on a set $T$, the coordinate rows indexed by $T$ are independent modulo the span of the specified $p_A$ if the equations have a solution. For each choice of rows with dependence modulo that span, one fixed relation with a nonzero coefficient among the coordinate rows forces a proper affine equation on the thresholds. Exclude its hyperplane.

There are only finitely many exclusions. Their complementary dense open sets have dense open intersection.

Fix $S\in X$, write $y=y(S)$, and set
$$
 T=\{i:y_i=\delta_i\},\qquad B=\{i:y_i\ge\delta_i\}.
$$
Then $T\subseteq S\subseteq B$. The gradient $\nabla f(y)$ belongs to the cone of the active outward normals. Otherwise separation gives a direction nonpositive on all active normals with positive directional derivative, feasible for a sufficiently small step. Thus
$$
        \sum_{A:p_A\cdot y=-1}\lambda_A p_A
              =\nabla f(y)+\sum_{i\in T}\mu_i e_i,\qquad
                     \lambda_A,\mu_i\ge0.
$$
The right side is strictly positive. The active $p_A$ are therefore nonempty and span affinely a full-support face $F$ of $P$, exposed by $y$. Their linear rank is $\dim F+1$ since the supporting hyperplane misses zero. Condition 2 gives $|T|\le N-1-\dim F\le N-1-d_*$.

The sets with maximizer $y$ are exactly the interval $[T,B]$. Necessity follows from condition 1 and feasibility. For sufficiency, the same active normals certify optimality for $T$ by concavity. Every intermediate set retains feasibility at $y$ and has no better value. In particular $B$ is a face.

Process the distinct intervals in increasing order of their maximum values of $f$, breaking ties arbitrarily. Any coface of $T$ outside its interval has strictly smaller maximum, because equality of values on nested feasible systems forces the same unique maximizer. It has therefore been removed. When $[T,B]$ is reached, $T$ is free with unique maximal coface $B$. Removing the interval is a collapse of the claimed size. This proves (1).

## 2. Equations for a full-support face

Discard any edges in no $k$-matching. They are cone vertices and may be restored by adjoining them to the top face of every collapse interval, leaving the bottom unchanged. If there is no $k$-matching the complex is a simplex. Otherwise let $E$ be the remaining edges, $N=|E|$, and $P$ the convex hull of the $k$-matchings on $E$. We show that every full-support face $F$ satisfies
$$
                    N-\dim F\le 3k-2 .                           \tag{2}
$$

Write $d_v$ for the incidence row of the edges at $v$, $a_U$ for that of the edges with both ends in $U$, and $\mathbf1$ for the all-ones row. By [Edmonds' matching polytope theorem](https://colefranks.github.io/18453/lecturenotes/3-polyhedral-notes.pdf#page=20) the convex hull of all matchings has inequalities
$$
        x\ge0,\qquad d_vx\le1,\qquad a_Ux\le (|U|-1)/2
                             \quad(|U|\text{ odd}).
$$
The multigraph version also follows by summing parallel coordinates, then randomly choosing a representative in each selected class with probabilities proportional to the original coordinates. The additional equation $\mathbf1 x=k$ gives exactly $P$. To see this, in the slice choose a probability distribution on matchings with the given expectation vector minimizing the variance of the size. If sizes vary there are two positive-mass matchings of sizes below and above $k$. Their symmetric difference contains an alternating path with one more edge of the larger matching. Swapping that component transfers one edge in size from the larger to the smaller, preserving the sum of the incidence vectors. Moving equal positive mass off both originals onto the two new matchings strictly reduces the variance, a contradiction.

Take $x\in\operatorname{relint} F$. It is positive since $F$ has full support. Thus $N-\dim F$ is the rank of the total row, the degree rows tight at $x$, and the odd-set rows tight at $x$. Indeed inactive inequalities permit small perturbations in both directions in the common kernel, and every active equation holds on $F$. Write $s$ for the number of tight degree rows, counting vertices. Then $s\le2k$.

### Laminar spanning

For an arbitrary subset $W$ of the vertices, take an inclusion-maximal laminar family $\mathcal L$ of tight odd sets of size at least three contained in $W$. Laminar means that two sets are either disjoint or one contains the other. Modulo the tight degree rows, their rows span the tight odd-set rows in $W$.

For the proof, let $A$ be any tight odd set in $W$ crossing some $B\in\mathcal L$, meaning that $I=A\cap B$, $D=A\setminus B$ and $D'=B\setminus A$ are nonempty. Write $U=A\cup B$ and $e(S,T)$ for the indicator row of the edges between disjoint sets.

* If $|I|$ is odd, then
  $$
            a_A+a_B=a_I+a_U-e(D,D').
  $$
  The bounds on $I,U$ sum to the value of the left side at $x$. Both are tight and $e(D,D')=0$ by positivity.
* If $|I|$ is even, then
  $$
            a_A+a_B=a_D+a_{D'}+\sum_{v\in I}d_v-e(I,V\setminus U).
  $$
  The bounds again sum exactly to the left side at $x$. Thus both differences are tight, every vertex of $I$ is tight, and the last row is zero.

Each new odd set crosses strictly fewer members of $\mathcal L$ than $A$ does. It does not cross $B$, and a member compatible with both $A$ and $B$ remains compatible with each new set. For this last assertion, a member contained in $B$ must be disjoint from $A$ or contained in $A$ if compatible with it. A member containing $B$ must then contain $A$, and a member disjoint from $B$ is disjoint from $A$ or contained in $A$. The identities therefore give the spanning claim by induction on the number of crossings. A set crossing none is already in the family by maximality or has zero row because it is a singleton.

For $U\in\mathcal L$, let its children be the maximal proper members it contains. Subtracting the masses $a_Bx$ of the children from $a_Ux$ gives
$$
       \frac{|U|-\sum_B|B|+\#\{\text{children}\}-1}{2}\ge1 .
$$
For no children this follows from size at least three. For one child the size gap is at least two, and for two or more the numerator is positive and even. These differences telescope. In particular $|\mathcal L|\le k$, and in case of equality every edge must be internal to a maximal member, by positivity. Then the total row is the sum of their rows.

### Counting independent equations

Suppose first that $s\le 2k-2$. Take $W=V$. In addition to the tight degree rows we need at most $k$ rows including the total row, by the equality case just discussed. This proves (2).

For a perfect matching polytope on $2k$ vertices every degree row is tight and the total is redundant. Fix a vertex $z$ and set $W=V\setminus\{z\}$. For an odd set $A$ the row difference
$$
             a_A-a_{V\setminus A}
             =\frac12\left(\sum_{v\in A}d_v-\sum_{v\notin A}d_v\right)
$$
shows that its complement is tight whenever $A$ is tight. Thus it suffices to take the laminar family on $W$. It includes $W$, which is tight with mass $k-1$ and has redundant row by the displayed identity. The telescope within $W$ gives $|\mathcal L|\le k-1$. Hence the rank is at most $2k+(k-2)=3k-2$.

If $s=2k$, all edges lie within those $2k$ vertices since $x>0$ and the total degree is $2k$. Delete isolated vertices and use the perfect case. If $s=2k-1$, every matching in $F$ covers these $2k-1$ vertices and exactly one further vertex. Every edge appears in some matching in $F$. There is therefore no edge with both ends outside the tight vertices. Identify all outside vertices into one, keeping edges individually labeled. The perfect matchings of this new graph are exactly the original $k$-matchings covering all the tight vertices. Their polytope is the face of $P$ specified by those degree equalities and has $F$ as a full-support face in the same coordinates. The perfect case proves (2) here too.

Finally, for a bipartite graph the odd-set inequalities follow from nonnegativity and the degree bounds on the smaller side within each odd set. If $s\le 2k-2$, adding the total row gives rank at most $2k-1$. If $s=2k-1$, one side has $k$ tight vertices because each side has total degree $k$. By positivity their degree rows sum to the total row. If $s=2k$, both sides have $k$ such vertices, which also gives a dependence among the degree rows. This proves $N-\dim F\le 2k-1$ in every bipartite case.

## 3. Sharpness

Inequality (1) now gives both upper bounds. By [Linusson, Shareshian and Welker, Corollary 1.2](https://arxiv.org/pdf/math/0410345#page=2), $X_k(K_{2k})$ is homotopy equivalent to a wedge of $((2k-3)!!)^2$ spheres of dimension $3k-4$. By [their Theorem 1.4](https://arxiv.org/pdf/math/0410345#page=3), $X_k(K_{k,k})$ is homotopy equivalent to a sphere of dimension $2k-3$. Nonzero reduced homology in dimension $d-1$ forces $C\ge d$. Indeed an elementary collapse at a face of size below $d$ either removes a whole simplex, leaves homotopy type unchanged by a free-face collapse, or removes a single maximal simplex of dimension below $d-1$. In the last case homology in degree $d-1$ is unchanged by the relative sequence. This proves sharpness.
