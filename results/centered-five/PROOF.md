# Five consecutive sums of uniform variables

[Question and references](README.md) · [Formal theorem](../../lean/WindowAnswer.lean) · [Exact checks](verify.py)

## The centered window

Let each of $I,J$ be uniform on $\{0,\ldots,m-1\}$, with arbitrary dependence, $m\ge1$. Record the distribution of $I+J-(m-1)$ in count units, multiplying probabilities by $m$. In the notation of Chaudhary and Khandelwal this is $\widehat P(m)$ with indices translated. We impose zero mass outside $-2,-1,0,1,2$, and use the coordinate order $(a,b,c,d,e)$ on those offsets. Offsets outside the original grid have mass zero.

**Theorem.** The resulting polytope is the convex hull of the nonnegative integer vectors satisfying

$$
a+b+c+d+e=m,\qquad 2a+b=d+2e,
$$

with one deletion. If $m\equiv2\pmod4$, omit $(m/2,0,0,0,m/2)$. Every retained vector occurs for a single permutation.

### Realization

The matrix $M_{ij}=m\Pr(I=i,J=j)$ runs over all doubly stochastic matrices. Its centered antidiagonal sums are linear in $M$. By Birkhoff–von Neumann they run over the convex hull of the corresponding permutation histograms. A forbidden offset has a nonnegative count for every permutation, so a convex combination with zero count there can use only permutations with zero count there at positive weight. This is the face argument of [the supplement, Theorem S3.1](https://arxiv.org/src/2610.24197v2/anc/supplement.pdf#page=4).

For a permutation matrix with entries at $(i,\sigma(i))$, reverse the row index by writing $j=m-1-i$ and $p(j)=\sigma(i)$. The offsets become $p(j)-j$. Consequently size and balance are necessary. For a permutation using only $\pm2$, the two classes of indices modulo four given by residues $\{0,1\}$ and $\{2,3\}$ are exchanged. They have different sizes for $m\equiv2\pmod4$. Balance already forces even $m$ in this case.

For sufficiency write the following pieces as multisets of offsets.

$$
L=\{0\},\quad A=\{-1,1\},\quad B=\{-2,2\},\quad
T=\{-2,1,1\},\quad \bar T=\{-1,-1,2\}.
$$

Remove the zeros and as many opposite pairs of each length as possible. If anything remains, the balance equation leaves copies of $T$ or copies of $\bar T$. Thus the decomposition using a single triangle orientation is unique. In particular the number of triangles is $|a-e|$.

The table lists permutations by their successive images starting at index zero. The offsets may be checked by subtracting the index from each entry.

| Pieces | Images |
|---|---|
| $L$ | $0$ |
| $A$ | $1,0$ |
| $T$ | $1,2,0$ |
| $\bar T$ | $2,0,1$ |
| $2B$ | $2,3,0,1$ |
| $B+L$ | $2,1,0$ |
| $B+A$ | $2,0,3,1$ |
| $B+T$ | $1,3,0,4,2$ |
| $B+\bar T$ | $2,0,4,1,3$ |

Place the permutations on consecutive intervals, adding the left endpoint to all their images. Displacements are unchanged. Pair off copies of $B$. If one is left, combine it with any other piece using the last four rows. The only failure would be an odd number of $B$ and nothing else, precisely the deleted vector. This constructs one representative of each histogram. Other permutations with that histogram need not split in this way.

## A vertex list of bounded size

Here and below, sums of pieces are sums of their count vectors. The following rule gives **exactly** the vertices, with repetitions discarded. For each choice of $D\in\{A,B\}$ and $U\in\{T,\bar T\}$ use

$$
h_{D,U}(p,q)=(m-2p-3q)L+pD+qU,\qquad
p,q\in\mathbb Z_{\ge0},\quad 2p+3q\le m.
$$

If $D=B$ and $m\equiv2\pmod4$, delete $(m/2,0)$ **before** taking endpoints. Take the two endpoints, when present, of the integer points on each of the following three lines.

$$
p=0,\qquad q=0,\qquad 2p+3q=m.
$$

If $m\equiv2\pmod4$, also include $A+(m/2-1)B$. For $m=2$ this repeats the vertex $A$.

**Proof.** Within each of the four families, one of the five coordinates vanishes. In order $(A,T),(A,\bar T),(B,T),(B,\bar T)$ the respective zero coordinates are $e,a,b,d$. Conversely every retained generator with the indicated coordinate zero belongs to that family, by the decomposition above. Nonnegativity makes each family hull a face. The parameterization is injective and affine, since $q=|a-e|$ has fixed sign choice on the face and $c=m-2p-3q$.

For $p,q>0$ and $m-2p-3q>0$, the point is the midpoint of $(p-1,q+1)$ and $(p+1,q-1)$. Both are allowed. The second point has strictly more slack, and the first has positive $q$, so neither is the deleted point. This is the argument of Lemma S3.2 of the supplement with the deletion checked. The three remaining lines are supporting lines. On each nonempty line exactly its two endpoints, counted once if equal, are extreme. This proves the list on the four faces.

For any remaining generator write
$h=cL+rA+sB+qU$ with $r,s>0$. At fixed $c,q,U,r+s$, varying $s$ gives an integer segment. Its endpoints have $r=0$ or $s=0$ unless the pure $B$ endpoint was deleted. In the latter case $q=c=0$, $m\equiv2\pmod4$, and the new endpoint is $A+(m/2-1)B$. This point is indeed extreme. On the face $c=0$ the equation $2(r+s)+3q=m$ forces $q$ even. Then $b+d=2r+2q$ has minimum two because the pure $B$ point was excluded. The unique minimizing generator has $r=1,q=0$. This completes the proof.

### Counts

For $1\le m\le10$ the list gives $1,2,5,5,9,6,9,9,9,10$, as computed in the supplement. For every $m\ge11$ the number is

$$
\boxed{\displaystyle 5+4\,\mathbf 1_{m\ {\rm odd}}
+4\,\mathbf 1_{3\nmid m}+3\,\mathbf 1_{m\equiv2\ ({\rm mod}\ 4)}.}
$$

Indeed the axes supply the all-loop point, two pure-pair directions and two triangle directions. On the slanted line the integer values of $q$ have the parity of $m$ and increase by two. For odd $m$, the least $q$ is one, contributing four vertices. For even $m$ the least is zero, already on an axis, except in the deleted $B$ family where it becomes two, contributing two vertices. In this exceptional case the mixed endpoint adds one more. The greatest $q$ contributes four more exactly when $3\nmid m$, since then $p>0$. At $m\ge11$ these positive endpoints are distinct within each family, and points with $pq>0$ from different families have different zero coordinates. At $m=10$ the two endpoints in the deleted $B$ family coincide at $q=2$, so the count formula would overcount by two. The eventual period is twelve.

## Five equally spaced sites with continuous uniform marginals

The same description completes the five-site counterpart of Corollary S3.1 of the supplement. For a positive integer $m$, let $F(m,j)$ be the probability vectors on positions $0,\ldots,4$ obtained from $P(m)$ by putting its mean at position $j$, with zero probability required elsewhere.

- $F(m,0)$ and $F(m,4)$ are point masses at their mean.
- $F(m,1)$ is the convex hull of
  $m^{-1}(\lambda_2+2\lambda_3+3\lambda_4,\lambda_1,\lambda_2,\lambda_3,\lambda_4)$
  over nonnegative integer $\lambda$ with $\sum_{\ell=1}^4\ell\lambda_\ell=m$, by Theorem S3.1 of the supplement. Reverse the coordinates for $F(m,3)$.
- $F(m,2)$ is the centered hull just proved, divided by $m$.

Given $y_i=y_0+i b$ for $0\le i\le4$, $b>0$, let $f$ be a probability vector on these sites. A necessary condition is mean one. Write $L'=1/b=n+\theta$ with $n=\lfloor1/b\rfloor$ and $0\le\theta<1$. With the mean condition, the following tests are necessary and sufficient for a representation as the sum of two variables uniform on $[0,1]$.

1. If $y_j=1$ and $\theta=0$, require $f\in F(n,j)$.
2. If $y_j=1$ and $\theta>0$, require
   $f\in\frac{\theta(n+1)}{L'}F(n+1,j)+\frac{(1-\theta)n}{L'}F(n,j)$, omitting the second term for $n=0$.
3. If $y_j<1<y_{j+1}$, require $\theta=0$ and
   $f\in \rho F(n,j)+(1-\rho)F(n,j+1)$, where $\rho=\operatorname{frac}(y_0/b)$.

These are weighted Minkowski sums. To see the tests, apply [Chaudhary–Khandelwal, Theorem 2.2](https://arxiv.org/pdf/2610.24197v2#page=5). If $y_j=1$, then $\lfloor y_0/b\rfloor=n-j$. The two fibers for $\theta>0$ have the same mean $n$ after the prescribed shift, and for $\theta=0$ only the shifted fiber remains. If $1$ lies strictly between sites, the theorem forces $\theta=0$, and $\lfloor y_0/b\rfloor=n-j-1$. The fibers have means $n-1,n$, hence positions $j,j+1$. Here $0<\rho<1$ so both fibers have positive weight. In every case no mass outside the five positions can cancel, so imposing the window separately on each positive-weight fiber is equivalent to imposing it on the resulting sum.
