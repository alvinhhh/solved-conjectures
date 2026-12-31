# The binary rank-two threshold

**Theorem.** Let $X$ be a finite family of distinct symmetric matrices of rank two over $\mathbb F_2$. The simplicial complex of subfamilies whose every subset sum has rank at most two is $3$-collapsible.

Over $\mathbb F_2$ the subset sums form the entire linear span. This proves the $r=2$ case of [Lew's Conjecture 3.5.13](https://www.math.cmu.edu/~alanlew/files/theses/phd%20thesis.pdf#page=76) even if the transpose equation is the sole skew-symmetry condition. The [six-matrix example](SYMMETRIC.md) shows the best possible constant here is three.

## 1. Stars and low-dimensional spans

Use column vectors in $V=\mathbb F_2^n$. For a plane $P$ with basis $u,v$, write $a(P)=uv^\mathsf T+vu^\mathsf T$. This is independent of the chosen basis since every invertible binary matrix of order two has determinant one. The symmetric rank-two matrices with image $P$ are precisely
$$
                      a(P)+dd^\mathsf T,\qquad d\in P.
$$
In coordinates with $P$ first this is the list of invertible symmetric binary matrices of order two. The vector $d$ records the diagonal, which transforms by $d\mapsto gd$ under $A\mapsto gAg^\mathsf T$.

For $u\ne0$ put
$$
  C_u=\{uv^\mathsf T+vu^\mathsf T+\epsilon uu^\mathsf T:v\in V,\ \epsilon\in\mathbb F_2\},
  \qquad S_u=X\cap C_u .
$$
This linear space has upper rank two, so $S_u$ is a simplex. A rank-two vertex belongs to it exactly when its image contains $u$ and its diagonal is zero or $u$. Call any face in such a simplex a star face.

**Claim.** Every non-star face spans a vector space of dimension at most three.

Let $U$ be the span of a face. Rank-two members of $U$ have pairwise intersecting image planes. Disjoint planes would give a rank-four sum in coordinates adapted to their direct sum. Consider two generators with distinct image planes $\langle u,v\rangle$ and $\langle u,w\rangle$ and diagonals $\alpha u+\beta v$ and $\gamma u+\eta w$. The determinant of their sum on the three coordinates $u,v,w$ is $\beta+\eta$, by the displayed rank-two formula. Thus $\beta=\eta$.

**Exceptional pair.** Suppose $\beta=\eta=1$ for some pair. Write $x,y$ for the respective diagonal vectors plus $u$. Then the two generators are $uu^\mathsf T+xx^\mathsf T$ and $uu^\mathsf T+yy^\mathsf T$. In the independent coordinates $u,x,y$ they generate the even-parity diagonal space $E$ of order three.

Every matrix of $U$ is supported on $W=\langle u,x,y\rangle$. Indeed a rank-one matrix with image outside $W$ gives rank three when added to a nonzero member of $E$. A rank-two matrix must meet all three coordinate planes of $W$ in its image. If that image were not contained in $W$ it could meet $W$ in at most a line, whereas the three planes have zero common intersection.

For $C\in U$ write
$$
           C=\begin{pmatrix}a&d&e\\ d&b&f\\e&f&c\end{pmatrix}.
$$
Its determinant is $abc+af+be+cd$. All translates by $E$ must be singular. Taking the three differences from the original determinant gives
$$
 (a+b+1)c+e+f=(a+c+1)b+d+f=(b+c+1)a+d+e=0 .
$$
Their sum is $a+b+c$. Plugging $a+b+c=0$ back in gives $d=e=f$. These leave at most three parameters.

**No exceptional pair.** If only one image plane occurs, its supported symmetric matrices have dimension three. Otherwise choose two planes meeting in a line $\ell$ and let $W$ be their sum. A plane in the family missing $\ell$ lies in $W$, since its intersections with the chosen planes are distinct lines. If there is such a plane, every plane lies in $W$ since any other plane outside $W$ would meet $W$ only in $\ell$ and miss that plane.

When all planes have common line $\langle u\rangle$, the condition $\beta=\eta=0$ on each distinct pair puts the entire face in $S_u$. In the remaining case all planes lie in $W$ and there is no common line. Each meets the others in at least two distinct lines, so every generator has zero diagonal. Alternating matrices supported on $W$ have dimension three. This proves the claim.
## 2. Collapse by span

For any finite vector configuration of rank $s$, one can collapse its simplex down to the family of nonspanning sets, charging $s$ per step. Order the vectors and process the bases in lexicographic order. For a basis $B$, let $T_B$ be $B$ together with the vectors spanned by those elements of $B$ that precede them. The subsets whose lexicographically first basis is $B$ are exactly $[B,T_B]$. Indeed greedy selection in order skips each such extra vector, whereas any other extra vector could replace a later member of $B$ in a basis. Consequently when $B$ is processed, its remaining cofaces are exactly this interval. The step is legal and these intervals remove exactly the spanning sets.

Process the distinct spans $M$ of non-star faces by decreasing dimension. Each $X\cap M$ is a simplex, since every element of $M$ has rank at most two. Its spanning sets are all non-star faces, since $M$ cannot be contained in a $C_u$. At this point all cofaces of these spanning sets with larger span have already been removed. No previous step removed a subset of $X\cap M$, since its span would be contained in $M$. Thus the preceding relative collapse on $X\cap M$ is legal in the whole remaining complex. The cost is at most three by the claim.

## 3. The union of stars

What remains is the union of the simplices $S_u$. Each nonalternating vertex belongs to just one star, indexed by its diagonal. Delete such vertices one at a time. Each has a greatest remaining coface, the remaining part of that star.

Two different stars now share at most the one vertex $a(\langle u,v\rangle)$ for their respective indices $u,v$. To collapse a star with ordered vertices $v_1,\ldots,v_m$ to its individual vertices, remove the edges $\{v_i,v_j\}$, $i<j$, in lexicographic order of $(i,j)$. At this step the greatest remaining coface is
$$
                  \{v_i,v_j,v_{j+1},\ldots,v_m\}.
$$
Earlier deletions exclude vertices before $v_i$ and strictly between $v_i$ and $v_j$. No other star contains the edge. Finally remove isolated vertices and the empty face. The entire sequence has cost at most three.
