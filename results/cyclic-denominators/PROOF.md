# A pattern forcing exponential denominators

[Question and scope](README.md) · [Continuous extension](CONTINUOUS.md) · [Facet heights](XRAY.md) · [Exact checks](verify.py)

Write $G=\mathbb Z/q\mathbb Z$ and fix $F\in G\setminus\{0\}$. Let $\Pi_F(q)$ consist of the functions $g:G\to[0,1]$ satisfying
$$
 g(0)=0,\qquad g(x)+g(F-x)=1,\qquad g(x)+g(y)\ge g(x+y).
$$
This is the finite minimal-function polytope for right side $F/q$, with $F$ represented in $\{1,\ldots,q-1\}$. By symmetry, the last inequality is equivalent to
$$
 g(x)+g(y)+g(z)\ge1\qquad(x+y+z=F).
$$
A *tight triple* gives equality. The arithmetic complexity $D(g)$ of a vertex is the least positive integer $D$ such that every $Dg(i)$ is integral. All vertices are rational by the rational defining system.

**Theorem.** For $N\ge4$ there exists a vertex with $D(g)\ge 2^{N-2}$ whenever $q\ge72N$ and $F=1$. This also holds for any unit $F$ by permuting the input coordinates. For $q\ge144N$ it holds for every nonzero $F$.

The same pattern leads to an exponential lower bound for continuous piecewise linear extreme functions, with a larger absolute constant in the grid size and a choice of $F$ for each $q$. The [continuous proof](CONTINUOUS.md) constructs the additive intervals required for this step.

## Five sets of minimizing pairs

Put $L=6N$. For $0\le i<L$ set
$$
 a_{6n+r}=2^n c_r,\qquad (c_0,c_1,c_2,c_3,c_4,c_5)=(2,3,4,5,6,3),
 \qquad h_t=\min_{i+j=t}(a_i+a_j).
$$
Use $A_n,B_n,C_n,D_n,E_n,F_n$ for the entries of block $n$ of a second word of real numbers. Here $F_n$ is a block entry, while $F$ without a subscript is the right side. Require this word to preserve only the following ties among minimizing pairs of $a$.

| Sum | Equal pair values | Block indices |
|---|---|---|
| $12n+1$ | $A_n+B_n=C_{n-1}+F_n$ | $1\le n\le N-2$ |
| $12n+6$ | $B_n+F_n=A_n+A_{n+1}$ | $0\le n\le N-2$ |
| $12n+7$ | $C_n+F_n=B_n+A_{n+1}$ | $0\le n\le N-2$ |
| $12n+8$ | $D_n+F_n=C_n+A_{n+1}$ | $0\le n\le N-2$ |
| $12n+9$ | $E_n+F_n=D_n+A_{n+1}$ | $0\le n\le N-2$ |
| $12n+9$ | $E_n+F_n=E_{n-1}+F_{n+1}$ | $1\le n\le N-3$ |

The minima, divided by $2^n$, are $5,6,7,8,9$ in order. One short exhaustive calculation proves this for every block. Extend the geometric word formally to negative indices by the same formula. Put $i=6n+u$, $j=6n+d-u$ with $d\in\{1,6,7,8,9\}$. A normalized index at least 18 contributes at least 16 by itself, so only $d-17\le u\le17$ matters. The full list of minimizing $u$ is as follows. The indicated pairs in the first table are within the finite word, even at the boundary.

| $d$ | Minimum | Minimizing $u$ |
|---|---:|---|
| 1 | 5 | $-4,0,1,5$ |
| 6 | 6 | $0,1,5,6$ |
| 7 | 7 | $1,2,5,6$ |
| 8 | 8 | $2,3,5,6$ |
| 9 | 9 | $-2,3,4,5,6,11$ |

## An increment that doubles

Put $x_n=B_n-A_n$. The four ties at offsets 6 through 9 show that $A_n,\ldots,E_n$ form an arithmetic progression of step $x_n$ and $F_n=A_{n+1}-x_n$ for $0\le n\le N-2$. The first tie now says
$$
 A_{n+1}-2A_n+A_{n-1}=2(x_n-x_{n-1}),\qquad 1\le n\le N-2 .
$$
Thus $A_{n+1}-A_n-2x_n$ is constant. The remaining tie at offset 9 gives
$$
 A_n+3x_n+A_{n+1}=A_{n-1}+4x_{n-1}+A_{n+2}-x_{n+1}.
$$
Substitute the constant relation on the two sides to obtain
$$
 x_{n+1}-x_n=2(x_n-x_{n-1}),\qquad 1\le n\le N-3.
$$

Suppose a face of $\Pi_F(q)$ enforces these ties on specified coordinates, and contains a point with $x_1-x_0>0$. Maximize this linear functional on the face and select a vertex of the maximizing face. It is a vertex of $\Pi_F(q)$, and $x_1-x_0\ge 1/D(g)$ there. Each $|x_n|\le 1/4$ because a five-term progression lies in $[0,1]$. Applying the bound to the last difference proves $D(g)\ge 2^{N-2}$. Summing all the differences also gives
$$
 \frac12\ \ge\ x_{N-2}-x_0=(2^{N-2}-1)(x_1-x_0),\qquad
 D(g)\ge 2^{N-1}-2.
$$

## Realizing the face for right side 1

Take $q\ge12L$. Use signed representatives
$$
 P_i=L+1+i,\quad 0\le i<L,\qquad R_t=1-2(L+1)-t,\quad 0\le t\le2L-2.
$$
Prescribe $g(0)=0$, $g(1)=1$ and
$$
 g(P_i)=1/3+\delta a_i,\qquad g(R_t)=1/3-\delta h_t
$$
for sufficiently small $\delta>0$ that these prescribed low values all lie in $[1/4,1/2)$. At the reflected sites use $g(1-x)=1-g(x)$, and put $1/2$ elsewhere.

Indeed $P$ runs from $L+1$ to $2L$ and $R$ from $1-4L$ to $-2L-1$. These intervals, their reflections and the two distinguished sites are disjoint modulo $q$. For a triple containing zero, symmetry gives equality. A triple avoiding zero with any value at least $1/2$ has sum of values at least one. The integer sum of three sites in $P\cup R$ is strictly between $1-q$ and $1+q$. Only two $P$ sites and one $R$ site can sum to one. They must be $P_i,P_j,R_{i+j}$, which satisfy the inequality by the definition of $h$. Each listed minimizing pair gives a tight triple.

Requiring these triples to remain tight cuts out a nonempty face, since every inequality is valid on the polytope. The designated coordinates are the values on $P$. At the prescribed point $x_1-x_0=\delta>0$, as needed. The Lean proof assigns $R$ values only for the sums used in the tie table. All unused pairs of reflected sites can retain value $1/2$.

## All nonzero right sides

Assume $q\ge24L$. After negating the coordinate if needed, write $F=-T$ with $1\le T\le q/2$. Choose $p\in\{L,2L\}$ so that
$$
 q\notin [2T+6p,\ 2T+6p+6L-6].
$$
The two candidate intervals are disjoint. Use $P_i=p+i$, $R_t=-T-2p-t$, the same assigned values and reflection about $F$.

The positive bands are $[p,p+L-1]$ and $[2p,2p+2L-2]$. The negative bands are their images under $x\mapsto -T-x$. They avoid $0,-T$, are pairwise disjoint, and the full span has length at most $T+12L-4<q$. For a triple of low sites subtract $F$ from the integer sum of the sites. For three $P$ sites the result lies in $(0,q)$, and for one $P$ with two $R$ sites it lies in $(-q,0)$. For three $R$ sites the negative of the result belongs to the displayed interval, contained in $(0,2q)$ and missing $q$. For two $P$ sites and a single $R$, the result is $i+j-t$ of absolute value less than $q$. Thus the same tight triples realize the desired face.
