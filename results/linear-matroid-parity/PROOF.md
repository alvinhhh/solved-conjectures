# Collapsing the families with no $k$ independent pairs

For the disproof of Conjecture 3.5.14, see the [six symmetric matrices](SYMMETRIC.md). The proof below gives the sharp bound for independent pairs and answers the alternating case of Conjecture 3.5.13.

Let $E$ label a finite list of pairs of vectors $(a_i,b_i)$ over a field. A set of labels is independent in pairs if the list of both vectors from every one of its pairs is linearly independent. Denote by $X_k$ the simplicial complex of subsets of $E$ containing no $k$ labels independent in pairs.

**Theorem.** For every $k\ge2$,
$$
                           C(X_k)\le 3k-3.
$$
Here $C$ denotes Wegner's collapsibility number with free-face size as the cost and reduction to the void complex. Equality is attained by the pairs of distinct standard basis vectors, one pair per edge of the complete graph on $2k$ vertices.

**Matrix consequence.** Let $\mathcal A$ be a finite family of rank-two alternating matrices of the same order over any field, and let $r\ge2$ be even. The complex of subfamilies whose linear span consists of matrices of rank at most $r$ is $3r/2$-collapsible. This gives the alternating-matrix assertion of [Lew, *Studies in topological combinatorics*, Conjecture 3.5.13](https://www.math.cmu.edu/~alanlew/files/theses/phd%20thesis.pdf#page=76). Here alternating means $A^\mathsf T=-A$ with zero diagonal. The diagonal condition follows automatically outside characteristic two. In characteristic two it is an explicit hypothesis.

The proof uses [the geometric collapse lemma](MATCHING.md#1-a-collapse-lemma), [the dimension bound on a tree of odd cuts](TREE.md), and the weighted linear matroid parity algorithm of [Iwata and Kobayashi](https://doi.org/10.1137/17M1141709). We give the reduction to the tree lemma, including the role of the dual variables and all the optimal bases. Only the cited algorithm and its invariants are used from weighted matroid parity.

## 1. Reduction to an exposed face

Discard labels in no independent $k$-tuple of pairs. They are cone vertices, and every collapse can be lifted by adding all of them to the top of each interval. If no such tuple exists, the complex is a simplex. Otherwise let $N$ count the remaining labels.

We may work in dimension $2k$. For a larger ambient dimension, project by a $2k$-row matrix of independent indeterminates over a rational function extension of the field. Every previously independent $2k$-tuple stays independent, since its determinant after projection is a polynomial that is nonzero at some coordinate projection. No dependent tuple becomes independent. Let $A$ be the resulting full-row-rank matrix of $2N$ columns. Its bases that are unions of pairs are called parity bases. We use the same letter for a parity base as a set of columns and as a set of pair labels.

Form the polytope $P\subseteq\mathbb R^N$ of parity bases, the convex hull of their label indicators. Fix a full-support face $F$, possibly $P$. Thus the parity bases in $F$ together use every label. For a weight vector $w$ exposing this face by **minimization**, those bases are exactly the minimum-weight parity bases. Write $w(B)$ for the sum of the weights of the pairs in $B$.

The weights exposing $F$ contain a relatively open subset of the space perpendicular to the differences of its points. Indeed they are defined there by finitely many strict comparisons with the other vertices. This space has dimension $N-\dim F$. It suffices to prove
$$
                                N-\dim F\le 3k-2.                 \tag{1}
$$
Then the geometric lemma gives $C(X_k)\le N-1-\min_F\dim F\le3k-3$. The equality example follows from the complete-graph homology in [§3 of the graph proof](MATCHING.md#3-sharpness).

## 2. The parity-base certificate

We use the following data from the terminating algorithm in [Iwata and Kobayashi, arXiv:1905.13371](https://arxiv.org/pdf/1905.13371). References here are to that version. Section 2 permits real line weights. Sections 3–5 give the invariants, and §11, Step 2 and Theorem 11.1, give the successful terminal state in the presence of a parity base. In particular there is no source line at termination. We need existence of the data over the field of the representation, without any bit-complexity assertion.

Let $V$ be the set of columns. The algorithm gives a minimum parity base $B$ and a laminar family $\Lambda$ of blossoms. There is one auxiliary pair per blossom $H$, its bud and tip. Write $T$ for the set of all auxiliary elements. The blossoms are subsets of $V\cup T$, each intersecting $V$ in a union of original pairs. Each contains its own tip, excludes its own bud, and contains both auxiliary elements of every proper descendant and no other auxiliary elements. Thus each blossom is odd. The sets $H\cap V$ are distinct and nonempty. These are the normal blossoms of §4, since there are no sources.

The augmented row set $B^*$ consists of $B$ and one element of each auxiliary pair. Put $T_L=T\cap B^*$ and $D=T\setminus B^*$. The algorithm supplies a matrix $C^*$ with rows $B^*$ and columns $(V\setminus B)\cup D$. Its submatrix on $T_L,D$ is invertible, and its Schur complement there is
$$
                   C=A_B^{-1} A_{V\setminus B}
$$
on the original indices, by the pivot invariant (BT1) of §4. Here $A_B$ is the square submatrix on $B$. Each auxiliary pair has a nonzero entry between its row and column by (BT2).

The dual variables $p$ on $V\cup T$ and $q_H\ge0$ satisfy (DF1)–(DF3) of §5:

* For an original pair $i$, the sum of the two prices is $w_i$.
* For every nonzero entry $C^*_{lr}$,
  $$
              p_r-p_l\ \ge\ \sum_{H:\,|\{l,r\}\cap H|=1} q_H.
                                                                    \tag{2}
  $$
* For each auxiliary pair, its column price minus its row price equals the $q_H$ of its blossom.

These conditions are used at the successful return of the algorithm. The optimality implication of their Theorem 6.1 alone would not give existence of this certificate.

## 3. Lifting every optimum

Use a left copy of $B^*$ and a right copy of $V\cup D$. The right copies of original columns are terminals. Copy prices and blossom memberships to both sides. Allow an assignment edge for every nonzero entry of $C^*$, and an identity edge between the two copies of each element of $B$. Identity edges satisfy (2) with equality. Each blossom now contains an odd number of vertices, since doubling $H\cap B$ adds an even number. It still places the two right terminals of each original pair on the same side of every cut.

Consider **any** optimal parity base $B'$. Put $X=B\setminus B'$ and $Y=B'\setminus B$ as column sets. Then $C[X,Y]$ is nonsingular by basis exchange in coordinates relative to $B$ (expand the determinant along the retained identity columns). Consequently
$$
                   C^*[T_L\cup X,\, D\cup Y]
$$
is nonsingular by the Schur complement identity. A nonzero determinant term gives a matching on these rows and columns, which we supplement by the identity edges of $B\cap B'$. This is a state covering all left vertices, all of $D$, and exactly the terminal pairs in $B'$.

In this state the sum of the left sides of (2) is
$$
              w(B')-w(B)+\sum_H q_H=\sum_H q_H.
$$
Indeed the original prices sum to the two basis weights and the auxiliary differences are given by (DF3). The sum of the right sides is $\sum_H q_H m_H$ where $m_H$ counts crossing assignment edges. Each $m_H$ is odd, since the uncovered terminals in the blossom are a union of pairs and internal edges cover two vertices. Thus $m_H\ge1$. It follows that every edge of the state satisfies (2) with equality and every blossom with $q_H>0$ has $m_H=1$.

Choose such a state for every optimum $B'$. Full support of $F$ gives coverage of every terminal pair in at least one state. Keep the positive blossoms and order them by inclusion, adding an outer root and making the parent the least strict container, or the root if none exists. Place each vertex at its least containing positive blossom, or at the root. Assign to each parent edge the length of its child blossom, namely $q_H$. Then (2) on the used edges is precisely the price equality of the tree lemma. Its hypotheses hold, including $|B^*|-|D|=2k$.

For fixed $N$ only finitely many patterns of trees, vertex locations and state families occur, up to relabeling auxiliary vertices. Indeed the blossoms have distinct nonempty intersections with the finite original set and only two auxiliary elements per blossom. No field entries are part of a pattern. For each pattern, the tree lemma puts its possible weights in a linear subspace of dimension at most $3k-2$. These finitely many subspaces cover the exposing weights of $F$. A finite union of proper linear subspaces cannot cover a relatively open nonempty subset of a real vector space. This proves (1) and hence the theorem.
## 4. Alternating matrices

Every rank-two alternating matrix $M_i$ can be written
$$
                           M_i=a_i b_i^\mathsf T-b_i a_i^\mathsf T
$$
with independent $a_i,b_i$. Indeed an alternating form of rank two consists of one nonsingular alternating plane and its radical in a suitable basis, and the change of basis gives the expression above. This also works in characteristic two.

Put $k=r/2+1$. If $k$ independent pairs occur then the sum of the corresponding matrices has rank $2k$. It is the product of the full-column-rank matrix of those vectors, an invertible block diagonal matrix with alternating $2$-by-$2$ blocks, and the transpose of the first matrix.

Conversely, suppose a linear combination of some matrices has rank at least $2k$. It has an invertible principal submatrix of order $2k$. To see this, pivot on any nonzero off-diagonal entry and its opposite, forming an invertible principal block of order two. The remaining Schur complement is alternating and has rank two less. Continue for $k$ steps and use the determinant identity on the chosen indices.

On the resulting coordinate set $J$, write $U_i=[a_i\ b_i]$. The Pfaffian of the principal submatrix is
$$
 \operatorname{Pf}\!\left(\sum_i t_i M_i[J,J]\right)
       =\sum_{i_1<\cdots<i_k}
           t_{i_1}\cdots t_{i_k}
           \det[U_{i_1}\ \cdots\ U_{i_k}]_{J}.
$$
This identity holds over the integers in formal variables. Over the rationals it follows by expanding the $k$th exterior power of the sum of $t_i a_i\wedge b_i$ restricted to $J$ and canceling $k!$. Both sides of the resulting identity have integral coefficients, so it specializes to every field. For the given combination the Pfaffian is nonzero since its square is the determinant. Hence a displayed minor is nonzero and there are $k$ independent pairs. This reasoning uses no generic substitution in the given field.

Alternating matrices have even rank by the same pivot argument. Thus the complex defined by the rank limit $r$ is exactly $X_k$ for these pairs. The bound $3k-3=3r/2$ follows.
