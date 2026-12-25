# Exponential height of X-ray facet rays

[Main page](README.md) · [Finite vertex construction](PROOF.md) · [Definitions and criterion](https://arxiv.org/pdf/2610.30058v1)

Chaudhary and Khandelwal study heights of facet rays of the X-ray polytope. Their [§7(5)](https://arxiv.org/pdf/2610.30058v1#page=32) records at least quadratic growth. The cyclic construction gives an exponential lower bound, while a minor bound gives an exponential upper bound. This does not classify the fan.

On $k=q+1$ sites, let $H_{\max}(k)$ be the largest height among the rays giving facets. For $q\ge288$ we obtain
$$
 2^{\lfloor q/72\rfloor-2}-1\ \le\ H_{\max}(q+1)\ \le\ 4\cdot6^{(q-2)/2}.
$$
In particular $\log H_{\max}(k)=\Theta(k)$.

## From a finite vertex to a facet

Take a vertex $g$ of $\Pi_1(q)$ as in the [finite theorem](PROOF.md). Write $u_i=g(i\bmod q)$ for $0\le i\le q$. The minimum of $u_i+u_j$ on $i+j=t$ is $g(t\bmod q)$ by subadditivity and the endpoint pairs $(0,t)$ for $t\le q$, $(q,t-q)$ for $t>q$.

The permutation fixing zero and mapping $i\in\{1,\ldots,q\}$ to the representative of $1-i$ in that same set is tight by symmetry. Row zero meets every column, hence the universal-vertex lemma of [Chaudhary and Khandelwal, §2](https://arxiv.org/pdf/2610.30058v1) gives total support. One can also see this directly. After identifying each column with its matched row, every row can reach row zero via column zero, and row zero can reach any row. A nonmatching edge closes to a directed cycle, and changing matches on that cycle uses the given edge. The undirected tight graph on the sites is connected and contains a loop at zero. Its number of bipartite components is zero.

Let $Z(u)$ consist of real site vectors preserving all equalities between minimizing pairs on each antidiagonal. For $w\in Z(u)$ subtract an affine function to make $w_0=w_q=0$. This gives a well-defined function on the cyclic group. Comparison with the endpoint pairs shows
$$
  w_i+w_j=w_{i+j}\quad\text{whenever}\quad g(i)+g(j)=g(i+j),
$$
now with indices modulo $q$. In particular $w_i+w_{1-i}=w_1$. Subtract $w_1g$ and call the result $v$. It preserves every active subadditivity equality and has $v_0=0$ and $v_i+v_{1-i}=0$.

If $g(i)=0$, nonnegativity and subadditivity give $g(ri)=0$ for every positive integer $r$. All these additions are tight, so $v(ri)=r v(i)$ and $v(i)=0$ by taking $r=q$. At sites where $g(i)=1$, symmetry gives the same vanishing. Consequently $g\pm\varepsilon v$ remain feasible for sufficiently small $\varepsilon>0$, since only finitely many strict inequalities remain. Extremality forces $v=0$. Thus $Z(u)$ is exactly the span of the constant vector, the index vector and $u$. They are independent since $u_0=u_q=0$ and $u_1=1$.

This proves the ray property. Total support gives $Z^*(u)=Z(u)$ and every antidiagonal has a supported edge. Hence the facet criterion of [Chaudhary and Khandelwal, §3](https://arxiv.org/pdf/2610.30058v1) applies, with dimension three and zero bipartite components.

## Height

Normalize $u$ as in the paper's definition of height. Subtract the least increment from every increment by adding a linear function, then multiply by a positive scalar so the resulting nonnegative integral increments $d_i$ have greatest common divisor one. This leaves the tight graph and $Z(u)$ unchanged. The height $H$ is $\max d_i$ and the least increment is zero. Thus for some $\lambda>0$ and constant $\alpha$,
$$
 u_{i+1}-u_i=\alpha+\lambda d_i .
$$
On the consecutive input sites $P_i$ the first steps $x_n$ in the finite proof are among these increments. Since $x_1-x_0$ is positive it is at least $\lambda$. Consequently
$$
 \lambda H\ge x_{N-2}-x_0=(2^{N-2}-1)(x_1-x_0)\ge(2^{N-2}-1)\lambda .
$$
Use $N=\lfloor q/72\rfloor$.

Conversely, for any ray on $q+1$ sites choose $q-2$ independent equations of the form $w_i+w_j-w_s-w_t=0$ preserving ties. These rows have norms at most $\sqrt6$. Indeed two distinct diagonal pairs with both entries equal would coincide, since their sums agree. Append the constraints $w_0=w_q=0$. They are independent on the affine subspace, leaving a one-dimensional kernel. The signed maximal minors give a nonzero integer vector on this line. By Hadamard's inequality each coordinate has absolute value at most $6^{(q-2)/2}$. Choose its sign to give the prescribed ray. The range of its increments is at most four times the coordinate bound and passing to primitive increments can only decrease the range. This proves the upper bound.
