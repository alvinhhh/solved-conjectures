# Counterexamples to Cazenave's Laplacian-energy conjecture N2b

Tristan Cazenave, [Lemmas and Conjectures in Spectral Graph Theory, v2](https://arxiv.org/pdf/2611.03879v2#page=4), 2026, §2, Table 1, row 40, and §10, pp. 23–24. See [the source notes](README.md#prior-work) for the literature search.

For every finite connected simple undirected graph $G$ of order $n\ge2$, size $m$, independence number $\alpha$ and Laplacian eigenvalues $\mu_i$ counted with multiplicities, the conjecture asks for
$$
LE(G)=\sum_i |\mu_i-d|\ \ge\ 2(n-\alpha),\qquad d=2m/n.
$$
It is false. The shortfall can grow linearly with order, and counterexamples can have arbitrarily large vertex connectivity.

## A 40-vertex example

Take the 16 cells of a $4\times4$ array, adjacent precisely when their rows and columns both differ. Add three disjoint copies of $K_8$. Choose one vertex per block and join the four chosen vertices in a cycle. This has $16\cdot9/2+3\cdot28+4=160$ edges and mean degree 8. Its independence number is 7. An independent set of array cells lies in a row or column, and a full row and one vertex of each clique can avoid all four chosen vertices.

The array graph has adjacency matrix $(J_4-I_4)\otimes(J_4-I_4)$ with eigenvalues $9,-3,1$. Its Laplacian has eigenvalues $0,12,8$. Before adding the cycle the four blocks together have exactly four Laplacian eigenvalues below 8, all zero. Adding edges increases the Laplacian in positive semidefinite order, so at most four eigenvalues can be below 8 afterward. Since $\sum_i(\mu_i-d)=0$ and every $\mu_i\ge0$,
$$
LE(G)=2\sum_{\mu_i<d}(d-\mu_i)\le 2\cdot4\cdot8=64<66=2(n-\alpha).
$$
In fact the first inequality is strict. Equality would require four zero eigenvalues, whereas a connected graph has just one. This estimate needs no approximation of the eigenvalues after joining the blocks.

## A rational certificate for the energy bound

The following argument gives the bound used in [Lean](../../lean/EnergySpectrum.lean) without computing a characteristic polynomial. Let $L$ be the graph Laplacian and write $K$ for the block diagonal matrix with blocks $J_{16}/2,J_8,J_8,J_8$, where $J_r$ is the $r\times r$ matrix of ones. Then $K$ is positive semidefinite and $\operatorname{tr}K=32$.

For each row and column of the array take its indicator vector minus one quarter of the array indicator, with zeros off the array. Write $\mathcal{W}$ for these eight vectors. Let $D$ be the four cycle edges and $e_i$ the vertex basis vectors. Then

$$
L-8I+K
=\sum_{w\in\mathcal{W}}ww^\top
+\sum_{\{i,j\}\in D}(e_i-e_j)(e_i-e_j)^\top .
$$

Indeed the first sum at array cells $i,j$ is the number of coordinates they share minus $1/2$. This equals the corresponding entry for the array Laplacian minus $8I$ plus $J_{16}/2$. Each clique contributes $8I-J_8$ to its Laplacian, canceling with its other two terms. The second sum supplies the added cycle.

For any unit Laplacian eigenvector $v$ of eigenvalue $\mu$, these two positive semidefinite matrices give

$$
v^\top K v\ge\max(0,8-\mu).
$$

Sum over an orthonormal eigenbasis. The sum on the left is the trace of $K$, so the energy is at most $2\operatorname{tr} K=64$. The [integer checker](gram.py) uses a Gram matrix for $2K$ and multiplies the displayed decomposition by 16 to clear all denominators.

## A family with independent control of order and connectivity

Take integers $s\ge4$, $t\ge1$, $1\le q\le\lfloor s(s-3)/4\rfloor$, and put $h=s(s-2)$. Arrange $t$ successive copies of the block list
$$
H_s,\ K_h,\ K_h,\ K_h
$$
on a cycle, where $H_s$ is the corresponding $s\times s$ array graph. Number the vertices of each block from zero, using row-major order for arrays. Between each successive pair of blocks, including the last and first, join the vertices with equal labels $0,\ldots,q-1$. These are $4tq$ distinct edges.

1. **Connectivity.** Any two distinct array cells have at least $(s-2)^2\ge q$ common neighbors. Deleting fewer than $q$ vertices therefore leaves each block connected and nonempty, and at least one edge survives in each linking matching. Deleting all $q$ designated vertices of one block separates its remaining vertices from the rest. Hence vertex connectivity is exactly $q$.
2. **Independence.** If an independent set contains two cells in a row, every other cell in the set must be in that row, and likewise for columns. Consequently $\alpha(H_s)=s$. The last row avoids the first $q$ vertices, as does the last vertex of each clique. Thus $\alpha=t(s+3)$.
3. **Mean degree.** There are $n=t(s^2+3h)$ vertices. Before adding the links, the array degree is $(s-1)^2=h+1$ and the clique degree is $h-1$. Hence
   $$
   n(d-h)=t(s^2-3h+8q)=t(-2s(s-3)+8q)\le0.
   $$
4. **Low eigenvalues.** The eigenvalues of $J_s-I_s$ are $s-1$ and $-1$. Tensoring, then subtracting the adjacency matrix from $(s-1)^2 I$, gives $0,s(s-1),h$ for $L(H_s)$. The nonzero clique Laplacian eigenvalues are $h$. On the subspace of vectors summing to zero separately on each block, the initial Laplacian is therefore at least $hI$. Every added edge contributes a square, preserving this lower bound on a subspace of codimension $4t$. By the min-max principle at most $4t$ eigenvalues are below $d\le h$.

Combining these gives
$$
LE(G)\le8th,\qquad 2(n-\alpha)-8th=2t(s-3)>0.
$$
In particular $s=4,q=1$ works for every $t$ with deficit at least $n/20$. For any prescribed connectivity $q$, choose $s$ large enough and then vary $t$ freely.

## Exact reproducibility

[The polynomial checker](verify.py) reconstructs the graph and checks [witness40.edges](witness40.edges), one undirected edge per line with labels 0 through 39. It computes the independence number by inclusion/exclusion of a vertex. Independently of the block argument it uses integer matrix powers and Newton identities to compute the characteristic polynomial of $L-8I$. As all roots are real, Descartes' sign counts at $x$ and $-x$ are exact (the two upper bounds sum to at most the degree after removing zero roots). There are four negative, 27 zero and nine positive roots. The checker prints all coefficients and tests several parameter choices. The family proof does not require these finite tests.
