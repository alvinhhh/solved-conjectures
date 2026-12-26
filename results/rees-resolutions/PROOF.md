# Resolving the Cayley table of a finite Rees matrix semigroup

## Result

Let $I,\Lambda$ be finite nonempty sets of sizes $m,n$, let $G$ be a finite group, and let $P=(p_{\lambda j})$ be a $\Lambda\times I$ matrix over $G$. Write
$$
 S=M(G,I,\Lambda,P),\qquad
 (i,g,\lambda)(j,h,\mu)=(i,gp_{\lambda j}h,\mu).
$$
A transversal of the Cayley table uses each row, each column and each product exactly once. A complete mapping is a permutation $f$ of $S$ for which $x\mapsto xf(x)$ is a permutation. Its graph is a transversal, and every transversal arises this way. A resolution partitions all cells into transversals.

**Theorem.** The following are equivalent.

1. The Cayley table of $S$ admits a resolution.
2. $S$ admits a complete mapping.
3. At least one of the following holds after normalizing $P$ to have a row and a column of identities.
   * $|G|$ is odd.
   * The Sylow $2$-subgroups of $G$ are noncyclic.
   * $mn$ is even.
   * Some normalized entry has even order.

This answers Problem 15.4 of Araújo, Bentz, Cameron, Hendrey and Kinyon [1]. Their Theorem 5.1 gives the equivalence of 2 and 3. A resolution contains a transversal. Assume 2 and fix any one transversal. We will construct a resolution, with no requirement that the chosen transversal occur in it.

## A smaller array

In the multiplication rule, the indices $i,\mu$ pass directly to the product. Remove them temporarily. Form an array with rows $(\lambda,g)$, columns $(j,h)$, and symbol $z=gp_{\lambda j}h$. Call a set of cells balanced if it uses each row $m$ times, each column $n$ times, and each symbol $mn$ times.

**Lemma 1.** A partition of this array into balanced sets gives a resolution of the Cayley table of $S$.

*Proof.* Fix one part $B$. First give its cells labels $i\in I$ so that each row sees every label once and each symbol sees every label $n$ times. To do this, view cells as edges from rows to symbols. Split each symbol vertex into $n$ vertices of degree $m$, distributing the incident edges arbitrarily in batches of size $m$. Both sides now have degree $m$. A finite regular bipartite multigraph of positive degree has a perfect matching by Hall's theorem, since counting incident edges gives the neighborhood inequality. Successive deletions of perfect matchings partition the edges into $m$ matchings, which supply the labels.

Next view these same cells as edges from columns to pairs $(i,z)$. Both sides have degree $n$. The same argument gives labels $\mu\in\Lambda$ occurring once at every column and once at every pair $(i,z)$.

The cell with labels $i,\mu$ now represents the full cell
$$
 ((i,g,\lambda),(j,h,\mu))
 \quad\text{with product }(i,z,\mu).
$$
The two labeling properties say exactly that this is a transversal as the cell ranges over $B$. Identify $I,\Lambda$ with cyclic index sets. Translating all $i$'s by a common shift and all $\mu$'s by another common shift preserves the transversal property. For each reduced cell the $mn$ shifts realize all $mn$ choices of the omitted indices exactly once. Taking all shifts for all parts proves the lemma. $\square$

If $G$ has a complete mapping $f$, take the part indexed by $t\in G$ to consist, in every block $(\lambda,j)$, of the cells
$$
 h=p_{\lambda j}^{-1} f(g)t.
$$
These parts partition the array. Each is balanced because $f(g)$ and $g f(g)$ both run over $G$ once in each block. This proves the assertion in this case.

## Lifting resolutions

**Lemma 2.** Suppose $N\trianglelefteq G$ has a complete mapping $f$. If $M(G/N,I,\Lambda,\bar P)$ has a resolution, so does $S$.

*Proof.* Fix representatives in $G$ for all cosets. For each quotient transversal and each $v\in N$, replace its cell with row $(i,\bar a,\lambda)$ and column $(j,\bar b,\mu)$ by the following $|N|$ cells, where $a,b$ are the chosen representatives and $p=p_{\lambda j}$.
$$
 \text{row }(i,a u,\lambda),\qquad
 \text{column }(j,p^{-1}f(u)v p b,\mu),\qquad
 \text{product }(i,a u f(u)v p b,\mu)
 \quad (u\in N).
$$
Normality and the two permutation properties of $f$ show that each of the three fibers is exhausted exactly once. Thus each fixed $v$ gives a full transversal. For a prescribed full cell above a quotient cell, its row determines $u$, then its column determines $v$ uniquely. The lifted transversals therefore partition the table. $\square$

## The cyclic construction

Suppose now that $G$ has no complete mapping. By [1, Lemma 5.3], it has a normal odd-order subgroup $N$ with quotient $C_q=\mathbb Z/q\mathbb Z$ for a power $q\ge2$ of two. The identity on $N$ is a complete mapping because squaring is bijective on an odd-order group. By Lemma 2 we need a resolution only for the quotient.

Normalize $P$ before taking the quotient, as in [1, Section 5]. With distinguished indices both denoted by $0$, replace $p_{\lambda j}$ by $p_{\lambda0}^{-1}p_{\lambda j}p_{0j}^{-1}p_{00}$. The map
$$
 (i,g,\lambda)\longmapsto (i,p_{00}^{-1}p_{0i}g p_{\lambda0},\lambda)
$$
is an isomorphism from the old semigroup to the normalized one, hence preserves transversals and resolutions. For the remainder write $p_{\lambda j}$ for the resulting additive quotient entries. The distinguished row and column vanish.

If $mn$ is odd, some quotient entry must be nonzero. Indeed, if all entries vanished, projecting a transversal of the normalized table over $G$ to the group coordinate of the quotient would give the sum
$$
 A=mn|N|\sum_{g\in C_q}g=q/2\ne0
$$
on each of the row, column and product lists, since every residue occurs $mn|N|$ times and all residues except $0,q/2$ cancel in opposite pairs. Since projected products would be sums of row and column coordinates, this would give $A=2A$, a contradiction.

We construct a balanced partition of the reduced quotient array. All group arithmetic below is modulo $q$. Choose offsets $\delta_{\lambda j}$ equal to zero or one. Give color $t\in C_q$ to the cell determined in each block and each row by
$$
 h=g+t+\delta_{\lambda j}-p_{\lambda j}.
 \tag{1}
$$
Every cell receives exactly one color. Each color has the required row and column counts. Within a block its symbols are
$$
 z=2g+t+\delta_{\lambda j}.
 \tag{2}
$$
Consequently each symbol of parity $t+\delta_{\lambda j}$ occurs twice, and the others do not occur in that block.

For $mn$ even, take equally many offsets of either kind. All parts are balanced, finishing this case.

For $mn$ odd, choose a nonzero entry $p_{11}$. Here we relabel its row and column by $1$, leaving the distinguished indices fixed. Both index sizes are then odd and at least three. By a change of generator of $C_q$, take $p_{11}=s$ with $s$ a power of two dividing $q/2$. Indeed, a nonzero representative has the form $s u$ with $u$ odd, and multiplication by $u^{-1}$ is an automorphism. We have $p_{00}=p_{01}=p_{10}=0$.

Choose $(mn+1)/2$ offsets zero and the rest one, subject to the four prescriptions below. There is room because $mn\ge9$. Each color $t$ now has $mn+1$ occurrences of each symbol of its own parity and $mn-1$ of every other symbol. Pair colors $t,t+1$ for $t=0,2,\ldots,q-2$. For each pair we exchange colors on selected cells so that both row and column counts stay fixed and color $t$ loses one copy of each even symbol and gains one copy of each odd symbol. The correction for $t+1$ is automatically the reverse. Different pairs use disjoint colors.

### Case $s\ge2$

Set all four offsets in the distinguished $2\times2$ submatrix to zero. Partition the integer interval $0,\ldots,q/2-1$ into consecutive intervals of length $s$. For each interval $D=[a,a+s-1]$ select the following rows and columns, indexed by $g\in D$.
$$
 R_a=(0,a),\quad R_g=(1,g)\ (g>a),\qquad
 C_a=(1,a+t),\quad C_g=(0,g+t)\ (g>a).
$$
Each $(R_g,C_g)$ has color $t$. Let $\sigma$ be cyclic predecessor on $D$, sending $a$ to $a+s-1$. Each $(R_{\sigma(g)},C_g)$ has color $t+1$. In fact for $g>a$ the column has block index $0$ and $(g-1)+(t+1)=g+t$. For $g=a$ the column has block index $1$, the new row has block index $1$, and $(a+s-1)+(t+1)-s=a+t$.

Exchange the colors of the two matchings. This preserves all row and column counts. Different intervals use distinct rows and distinct columns. By (2), color $t$ loses the multiset $\{2g+t:g\in D\}$ and gains $\{2g+t+1:g\in D\}$, since $\sigma$ permutes $D$. As $g$ runs from $0$ to $q/2-1$, the residues $2g+t$ are exactly the even residues without repetition and $2g+t+1$ are exactly the odd ones. This gives the required correction.

### Case $s=1$

Set $\delta_{01}=1$ and $\delta_{00}=\delta_{10}=\delta_{11}=0$. For each $0\le g<q/2$ use rows $(0,g),(1,g+1)$ and columns $(1,g+t+1),(0,g+t+1)$, in those orders. Equations (1) and (2) give the color and symbol matrices
$$
 \begin{pmatrix}t&t+1\\t+1&t\end{pmatrix},
 \qquad
 \begin{pmatrix}2g+t+1&2g+t+1\\2g+t+3&2g+t+2\end{pmatrix}.
$$
Exchange the two colors in this rectangle. It preserves both margins and replaces one $2g+t+2$ by one $2g+t+3$ in color $t$. The rectangles are disjoint, and these changes exhaust the even and odd symbols once each, including for $q=2$.

Both cases give the balanced partition. Lemma 1 resolves the quotient table and Lemma 2 resolves the original table. This proves the theorem. $\square$

## Consequence for arbitrary finite semigroups

A resolution labels the cells by their transversals, giving a Latin square orthogonal to the multiplication table. The implication that an orthogonal mate forces simplicity also appears in [2, Lemma 2.1], via counting preimages. For a resolution there is a direct argument. A proper nonempty two-sided ideal $J$ forces every transversal to pair all rows of $J$ with the columns of $J$. The $|J|$ rows already exhaust all $|J|$ products in $J$, so no outside row can use a column of $J$. Thus cells crossing the cut cannot belong to any transversal. Every finite simple semigroup is a Rees matrix semigroup without zero by the Rees–Suschkewitsch theorem. Hence a finite semigroup has a resolution exactly when it is simple and admits a complete mapping. In particular adjoining a distinct absorbing zero to a nonempty Rees matrix semigroup precludes a resolution.

## References

[1] J. Araújo, W. Bentz, P. J. Cameron, K. Hendrey and M. Kinyon, [Complete Mappings of Semigroups](https://arxiv.org/abs/2608.25092v1), 25 August 2026. See [Problem 15.4, p. 60](https://arxiv.org/pdf/2608.25092v1#page=60), [Section 5, pp. 12–14](https://arxiv.org/pdf/2608.25092v1#page=12), and Section 4 for the structure of principal factors.

[2] [Orthogonal Semigroup Operations on Finite Sets](https://doi.org/10.5281/zenodo.25131276), December 2026, Lemma 2.1, p. 4. Its subject is Problem 15.7, where both operations are required to be associative. The preimage count in the proof of Lemma 2.1 only needs orthogonality of the other operation.
