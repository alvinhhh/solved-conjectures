# A binary lift with diagonal vectors

Let $A_i$ be a finite list of symmetric matrices of rank two over $\mathbb F_2$, with diagonal vectors $z_i$. Let $k\ge2$. A set of indices is a face if every subset sum of its matrices has rank at most $2k-2$.

**Theorem.** The complex is $(3k-3)$-collapsible if $\dim\langle z_i\rangle\le3$, or if $k=2$ with no condition on the diagonals. This gives another proof of [the binary threshold-two result](BINARY.md) and covers all even thresholds for the indicated class of diagonals.

The argument also gives a sufficient test in diagonal dimension four and exhibits the obstruction to dropping the dimension hypothesis from this particular reduction.

## 1. An alternating polynomial over the binary cube

Write $u\wedge v$ for $uv^\mathsf T+vu^\mathsf T$ or the corresponding exterior vector. Adjoin a new coordinate $e$ to the original space $V$. For any symmetric binary matrix $M$ with diagonal $z$ put
$$
 L(M)=\begin{pmatrix}M+zz^\mathsf T&z\\z^\mathsf T&0\end{pmatrix}.
$$
This matrix is alternating and has rank $2\lceil\operatorname{rank}(M)/2\rceil$. Indeed $z$ is orthogonal to $\ker M$ because $v^\mathsf T Mv=z^\mathsf T v$ over the binary field. Thus $z$ belongs to the column space of $M$. Adding the last row to the top rows with multipliers $z$ replaces the upper left block by $M$. The first block of columns then has rank $\operatorname{rank}(M)$, and the last column adds at most one. Evenness of alternating rank proves the formula.

Call an index marked if $z_i\ne0$. At unmarked indices write $A_j=a_j\wedge b_j$. At marked indices write
$$
 A_i=z_i z_i^\mathsf T+z_i\wedge p_i,\qquad w_i=p_i+e .
$$
Indeed $z_i$ belongs to the image plane. In coordinates carrying it to the first basis vector and its plane to the first two coordinates, the diagonal is $(1,0,\ldots,0)$ since diagonal vectors transform covariantly under binary congruence. Nonsingularity on the two coordinates forces the off-diagonal entry to be one.

For a binary vector $x$ the value $L(\sum_i x_i A_i)$ agrees with the specialization of the alternating polynomial
$$
 B(x)=\sum_{j\ \mathrm{unmarked}}x_j a_j\wedge b_j
       +\sum_{i\ \mathrm{marked}}x_i z_i\wedge w_i
       +\sum_{i<j\ \mathrm{marked}}x_ix_j z_i\wedge z_j .
$$
The identity uses $x_i^2=x_i$ on the binary cube. The displayed polynomial itself is alternating even on indeterminates.
## 2. When the new pairs detect a forbidden support

Make an ordinary list of vector pairs with attached original supports:
$$
 \begin{array}{lll}
 P_j=(a_j,b_j)&\{j\}&j\text{ unmarked},\\
 P_i=(z_i,w_i)&\{i\}&i\text{ marked},\\
 Q_{ij}=(z_i,z_j)&\{i,j\}&i<j\text{ marked}.
 \end{array}
$$
Ignore dependent pairs. A selection consists of $k$ jointly independent pairs. Its attached supports are disjoint, since reusing a marked index would repeat $z_i$.

Use the [Pfaffian expansion](PROOF.md#4-alternating-matrices) for all principal submatrices of $B$ of order $2k$. The vector of Pfaffians, indexed by the coordinate subsets of size $2k$, belongs to the corresponding exterior power over the polynomial ring. Each nonzero summand comes from a selection, so it is multilinear. For disjoint sets $J$ of unmarked indices and $T$ of marked indices, the coefficient on $\prod_{i\in J\cup T}x_i$ is
$$
 \Omega_J\wedge z_T\wedge\!\!
 \sum_{\substack{I\subseteq T\\ |I|=s}}\;\bigwedge_{i\in I}w_i,
 \qquad
 \Omega_J=\bigwedge_{j\in J}(a_j\wedge b_j),\quad
 z_T=\bigwedge_{i\in T}z_i,\quad s=2k-2|J|-|T|.              \tag{1}
$$
In fact $I$ records the marked $P_i$ used. The elements of $T\setminus I$ are paired by $Q$'s in an odd number of ways, including one way for the empty set. For a fixed $I$ either the whole wedge is zero or every pairing contributes it. Signs disappear over $\mathbb F_2$.

For any support $S$, set the other variables to zero. A nonzero multilinear polynomial has a nonzero value on the binary cube, by induction on the number of variables. Alternating rank at least $2k$ is equivalent to some principal Pfaffian of order $2k$ being nonzero, by successive two-coordinate pivots. Thus $S$ is forbidden exactly when (1) is nonzero for some $J\cup T\subseteq S$. In particular every forbidden set contains the support of a selection.

Conversely, take a selection and its $J,T,I$. Put $t=|T|$. All factors of $\Omega_J\wedge z_T$ are independent, and adjoining the $w_i$ for $i\in I$ preserves independence. If $s=0$ or $s=t$, formula (1) is a single nonzero wedge. If $s=1$, then $t$ is odd, so $\sum_{i\in T}w_i$ has last coordinate one while all the preceding factors lie in $V$. This again gives a nonzero coefficient. For $t\le3$ these cases are exhaustive since $0\le s\le t$ and $t-s$ is even. The hypothesis on diagonal dimension forces $t\le3$. For $k=2$ the only additional possibility is $t=4,s=0$, already covered. Hence under either hypothesis the forbidden sets are exactly those containing the support of a selection.
## 3. Cost and collapse

In this section no dimension assumption is needed. We bound the collapsibility of the complex avoiding selection supports. Give each index a nonnegative real cost $c_i$ and lift it by
$$
             C(P_i)=c_i,\qquad C(Q_{ij})=c_i+c_j.
$$
The total cost of a selection is the cost of its support, counted once. Suppose there is at least one selection, since otherwise the complex is a simplex. Write $U$ for the union of the original supports of all minimum-cost selections and $D$ for the pair names used in at least one such selection. The cost map $\mathbb R^U\to\mathbb R^D$ is injective.

To see this, fix a minimum selection. Every $P_i$ in it already records its own cost. For any $Q_{ij}$ in it, first suppose no marked $P$ is present. Replacing $Q_{ij}$ by $P_i$ preserves independence since all other vectors lie in $V$ and $w_i$ lies outside $V$. It cannot increase cost. Thus $P_i$ is used in a minimum, and likewise $P_j$.

If there are marked $P$'s, reduce modulo the span of the factors of $\Omega_J\wedge z_T$. The selected $w_l$, $l\in I$, are independent in the quotient. The vector $w_i$ has nonzero image by its last coordinate. It can replace some $w_l$ while preserving independence, by choosing a nonzero coefficient in its expansion if it lies in their span, and choosing any $l\in I$ otherwise. Replace $P_l,Q_{ij}$ by $P_i,Q_{lj}$ with unordered subscripts. The support and cost are unchanged. This works for either endpoint. Hence every index in $U$ has its own $P$ in $D$, proving the claim.

Restrict the ordinary parity problem to $D$. The minima there are exactly the old minima and define a full-support face $F$. The [parity dimension bound](PROOF.md#1-reduction-to-an-exposed-face) gives $|D|-\dim F\le3k-2$. The linear span of the minimum-selection indicators on $D$ has dimension $\dim F+1$ by their common nonzero coordinate sum. Injectivity therefore gives
$$
 |U|-\operatorname{rank}_{\mathbb R}\{\mathbf 1_{\operatorname{supp} B}:B\text{ minimum}\}
 \le |D|-\dim F-1\le3k-3.
$$
Indeed a cost perturbation on $U$ vanishing on all minimum supports lifts to one vanishing on all these selection indicators. This is exactly the inequality required by [the nonnegative collapse lemma](MIXED.md#3-a-nonnegative-version-of-the-collapse-lemma). Its proof applies verbatim with multiplicities given by support indicators, whose coordinate sums are at most $2k$. This proves the theorem.
## 4. A test and a limitation in diagonal dimension four

Suppose the diagonal span has dimension four. The only extra case to test for a selection is $t=4,s=2$. Project the four vectors $p_i$ to the quotient of $V$ by the span of the factors of $\Omega_J\wedge z_T$, writing their images as $u_1,\dots,u_4$. Formula (1) vanishes precisely when these four images can be grouped into two equal pairs.

Indeed the required two-vector in the enlarged quotient is $\sum_{i<j}(e+u_i)\wedge(e+u_j)$. Its $e$-component forces $\sum_i u_i=0$ if it vanishes. Given this sum, write the four images as $u,u+a,u+b,u+a+b$. The two-vector becomes $a\wedge b$, which vanishes over $\mathbb F_2$ precisely if $a=0$, $b=0$ or $a=b$. This proves the test. In particular the theorem also holds in diagonal dimension four if no selection with $t=4,s=2$ has this pairing of images.

For a failure of the unrestricted selection criterion, let $z_1,z_2,z_3,z_4,p,q$ be independent in $V$. Use four marked matrices as in §1, with $p_1=p_2=p$ and $p_3=p_4=q$. A sum in either two-label group has matrix in its three own coordinates
$$
                \begin{pmatrix}a&0&a\\0&b&b\\a&b&0\end{pmatrix}.
$$
Its determinant is zero since $a^2b+ab^2=0$ for binary $a,b$. It has rank two whenever $(a,b)\ne(0,0)$. The two groups use disjoint blocks in adapted coordinates, so the maximum binary rank is four. Nevertheless $P_1,P_3,Q_{24}$ have six independent columns. Thus for $k=3$ there can be a selection even though the whole family is a face. This is a failure of the reduction, leaving the general binary bound open.
