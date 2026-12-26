# Constructing complete mappings one rank at a time

[Statement and checks](README.md) · [The group algorithm](GROUP.md)

Let $V=\mathbb F_q^d$ with $d\ge 1$. We act on row vectors on the right. A complete mapping of a finite semigroup is a permutation $f$ for which $X\mapsto Xf(X)$ is also a permutation.

**Theorem.** Every rank $k<d$ admits a permutation of its matrices for which the products permute the same rank. The algorithms below produce all entries in deterministic time polynomial in the number of matrices of that rank and their encoding length. The same holds at rank $d$ except for $d=1$ with $q$ odd and $(d,q)=(2,2)$. Exactly these exceptions prevent a complete mapping of the whole monoid.

The existence classification and the exceptional anchored constructions are due to [Araújo, Bentz, Cameron, Hendrey and Kinyon, §8](https://arxiv.org/pdf/2608.25092v1#page=36). To answer [their Problem 15.1](https://arxiv.org/pdf/2608.25092v1#page=59), we give explicit procedures. A single exchange in a rectangle of complementary subspaces handles both exceptional types of proper layer.

## 1. Separating the layers

At rank zero fix the zero matrix. For any rank layer with an extra absorbing symbol for products of lower rank, fix that symbol too. Products in the construction keep their rank, so this gives a complete mapping of the principal factor. At the minimum rank the singleton needs no extra symbol under the convention that leaves a minimal ideal unchanged.

Conversely, in a complete mapping of the monoid write $t(X)=Xf(X)$. Both $t$ and $t\circ f^{-1}$ are permutations that cannot raise rank. Each preserves rank along every cycle. Hence $f$ also preserves rank. In particular the unit group must have a complete mapping. The [group algorithm and its two obstructions](GROUP.md) handle this layer. Taking the union of the rank permutations gives the whole monoid whenever the unit group allows it.

## 2. Coordinates and complements

Fix $0<k<d$, put $W=\mathbb F_q^k$ and $G=\mathrm{GL}_k(q)$. Choose a surjection $\pi_i:V\to W$ for each codimension $k$ kernel and an injection $\iota_\lambda:W\to V$ for each dimension $k$ image. The number $N$ of choices on either side is the same by duality. Use residues modulo $N$ to index each side. A rank $k$ matrix has unique coordinates
$$
 (i,g,\lambda)=\pi_i g\iota_\lambda,\qquad g\in G.
$$
Indeed the kernel and image give $i,\lambda$, and the induced isomorphism from the quotient by the kernel to the image gives $g$.

Write $p_{\lambda j}=\iota_\lambda\pi_j$. Call a position supported when this $k$ by $k$ matrix is invertible, equivalently when the two subspaces are complementary. At a supported position the product is
$$
 (i,g,\lambda)(j,h,\mu)=(i,g p_{\lambda j} h,\mu).
$$
Otherwise the rank drops. On each side every vertex has degree $c=q^{k(d-k)}$ in the bipartite support graph. Indeed, relative to any one complement, the other choices including that complement are graphs of arbitrary linear maps from the complement to the fixed subspace.

Use a perfect matching $M$ from images to kernels. In any positive regular bipartite multigraph the edges from a set of vertices on one side can be accommodated only by at least as many neighbours, so Hall's theorem applies. Repeatedly deleting a perfect matching decomposes an $r$-regular bipartite multigraph into $r$ matchings, keeping parallel edges distinct. We will also use this procedure in §5.

## 3. The ordinary formula

Whenever $G$ has the [complete mapping $F$](GROUP.md), use
$$
 f(i,g,\lambda)=
 \big(M(\lambda),p_{\lambda,M(\lambda)}^{-1}F(g),i+\lambda\big).
$$
The first coordinate recovers $\lambda$, the last then gives $i$, and the middle gives $g$. Products have coordinates $(i,gF(g),i+\lambda)$, again a permutation.

## 4. One exchange for the two exceptional cases

Suppose $k=1$ and $q$ is odd, or $k=2$ and $q=2$. We first select the coordinate maps at four positions. Write $V=W\oplus\mathbb F_q\oplus\mathbb F_q^{d-k-1}$. For a column $u$ and a row $v$, take
$$
 \begin{aligned}
 \iota_A(x)&=(x,xu,0), & \iota_B(x)&=(x,0,0),\\
 \pi_C(x,t,w)&=x, & \pi_D(x,t,w)&=x+tv.
 \end{aligned}
$$
The corresponding array is
$$
 \begin{pmatrix}I&T\\ I&I\end{pmatrix},\qquad T=I+uv.
$$
In both cases the two images are distinct, the two kernels are distinct, and all four positions are supported. Choose an epimorphism $\chi:G\to\mathbb Z/(2s)$ with odd kernel $H$ and $\chi(T)=s$ as follows.

* For $k=1$, use $u=1,v=-2$. Here $T=-1$. Label the cyclic group $\mathbb F_q^\times$ by exponents of a generator, with $2s=q-1$ and $H=1$.
* For $k=2$ over $\mathbb F_2$, use $u=(1,0)^{\mathsf T}$ and $v=(0,1)$. The nonidentity involution $T$ interchanges two of the three nonzero vectors. The action identifies $G$ with $S_3$, so parity gives $s=1$ and $|H|=3$.

Take one copy of each supported position and $N-c$ extra copies of the matching $M$. There are $N^2$ occurrences with degree $N$ on both sides. Give $\lceil N^2/2\rceil$ occurrences offset $\delta=0$, including one each at $AC$ and $BD$, and the rest offset $\delta=1$. This is possible since $N\ge 2$.

In each occurrence at $\lambda j$, for each residue $a$ take the pair
$$
 (\lambda,a)\longrightarrow(j,b),\qquad
 b=a+\delta-\chi(p_{\lambda j}).
$$
Each row and each column of these pairs occurs $N$ times. The symbol $a+\chi(p_{\lambda j})+b=2a+\delta$ runs twice through its parity class. If $N$ is even, every symbol already occurs $N^2$ times. For odd $N$, each even residue occurs once too often and each odd residue once too little.

For odd $N$ only, remove the pairs below from the designated zero-offset occurrences.
$$
 (A,a)\to(C,a)\quad(0\le a<s),\qquad (B,0)\to(D,0).
$$
Insert
$$
 \begin{aligned}
 (A,a)&\to(C,a+1) &&(0\le a<s-1),\\
 (A,s-1)&\to(D,0),\\
 (B,0)&\to(C,0).
 \end{aligned}
$$
The rows and columns agree as multisets. The removed symbols are $0,2,\ldots,2s-2$ and an extra zero. The inserted symbols are $1,3,\ldots,2s-3$, then $(s-1)+s=2s-1$ and zero. For $s=1$ the first inserted range is empty. This corrects every count while using only supported positions.

## 5. Restoring the group and the outer coordinates

Choose representatives $R_a$ with $\chi(R_a)=a$. For each remaining pair at position $\lambda j$ write $p=p_{\lambda j}$. For all $z\in H$, take the pairs $(\lambda,g)\to(j,h)$ given by
$$
 g=R_a z,\qquad h=p^{-1} z p R_b,\qquad
 g p h=R_a z^2 p R_b.
$$
As $z$ varies, the first two entries $g,h$ run through their respective fibres once by normality. The product runs through the symbol fibre once because squaring permutes an odd order group, with inverse raising to $(|H|+1)/2$. We now have $N$ occurrences per $(\lambda,g)$ and $(j,h)$ and $N^2$ per product $w=gph$.

It remains to assign two indices to each occurrence.

1. Make the occurrences edges from $(\lambda,g)$ to $w$. Split each $w$ into $N$ vertices of degree $N$ by grouping its incident occurrences arbitrarily in batches of $N$. Decompose the resulting $N$-regular graph into perfect matchings labelled by $i$. Each $(\lambda,g)$ occurs once with each $i$, and each $(i,w)$ occurs $N$ times.
2. Use the same occurrences as edges from $(j,h)$ to $(i,w)$. Both degrees are $N$. Decompose into perfect matchings labelled by $\mu$.

Output $(i,g,\lambda)\mapsto(j,h,\mu)$ for every occurrence. Step 1 gives every input once. Step 2 gives every output and every product $(i,w,\mu)$ once. This completes the construction.

## 6. Cost and choices

Fix an order of field elements, enumerate coordinate arrays lexicographically, retain one frame for each subspace by elimination, and use the four prescribed frames where required. Test generators of $\mathbb F_q^\times$ by listing powers if needed. All arbitrary finite choices above can be made in the induced order, including tie breaking in the usual augmenting-path algorithm for matchings.

Write $R=N^2|G|$ for the size of the rank layer. There are $N|G|$ full rank $k$ by $d$ frames, and
$$
 N|G|=\prod_{j=0}^{k-1}(q^d-q^j)\ge q^{kd}/4.
$$
Indeed the first factor in the corresponding product of $(1-2^{-j})$ for $j\ge 1$ is $1/2$, and the remaining product is at least $1-\sum_{j\ge 2}2^{-j}=1/2$. Thus even testing all rectangular arrays on either side uses at most $4N|G|$ candidates per side. The group table needed here is a list of $|G|$ values of $F$ and can be produced by the recursion in [GROUP.md](GROUP.md). Both multigraphs have $R$ edges. Each decomposition uses at most $N$ matchings, each obtainable by at most $R$ searches on at most $R$ edges. This proves polynomial cost in explicit output size with standard finite field arithmetic. The rank zero case needs only its single output.
