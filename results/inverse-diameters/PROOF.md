# Which diameters maximize the inverse connective eccentricity index?

[Question and prior work](README.md) · [Exact calculator](classify.py) · [Lean theorem](../../lean/InverseSelection.lean)

Fix integers $4\leq\Delta<n$. Among all finite simple trees $T$ with $n$ vertices and maximum degree **equal to** $\Delta$, consider

$$
I(T)=\sum_{v\in V(T)}\frac{\operatorname{ecc}_T(v)}{\deg_T(v)}.
$$

Distances and diameters count edges. We give an explicit rule for **all** diameters of trees maximizing $I$, retaining every tie. Two blocks of at most five candidates each give at most **nine distinct candidates** in total. The locations of the candidates require only signs of low-degree polynomials, with a binary-search implementation.

Sections 1–2 give a self-contained reduction to the canonical scores of [Rupnik Poklukar, Theorem 4.6 and Proposition 5.1](https://arxiv.org/pdf/2612.16448v1#page=8). The new diameter selection rule is in Sections 3–6.

## 1. Reduction to caterpillars

Let $v_0,\ldots,v_D$ be a diameter path. Every vertex $x$ projects onto a unique path vertex $v_i$, at some distance $t$ from $x$. Indeed, each component off the path has just one attachment, by connectedness and acyclicity. The distances to the endpoints show that $t\leq\min(i,D-i)$ and

$$
\operatorname{ecc}(x)=t+\max(i,D-i).
$$

For the upper bound, a vertex of height $u$ at column $j$ is at distance at most $t+|i-j|+u$. If $j\leq i$, use $u\leq j$, and if $j\geq i$, use $u\leq D-j$. The endpoints attain the bound.

Suppose some vertex is at height at least two. Choose a vertex $y$ of greatest height and write $x$ for its parent towards the path. All children of $x$ are leaves, and $x$ lies off the path. Write $d=\deg(x)\geq2$, $e=\operatorname{ecc}(x)$ and $u=v_D$. Then $\operatorname{ecc}(y)=e+1\leq D$.

Detach all $d-1$ children of $x$ and join them to $u$. This preserves the tree property and exchanges the degrees of $x$ and $u$, preserving the exact maximum degree. Unmoved vertices retain their distances to the old endpoints, so their eccentricities cannot decrease. The moved leaves now have eccentricity $D+1$, witnessed by $v_0$. No distance exceeds this because the old tree with the moved leaves removed still has diameter $D$.

The combined change at $x,u,y$ is at least

$$
\left(e+\frac Dd+D+1\right)-\left(\frac ed+D+e+1\right)
=\frac{D-e}{d}>0.
$$

All other terms are nondecreasing. Consequently every **global** maximizer is a caterpillar with all vertices on or adjacent to its diameter path. This move can change the diameter. We will only compare caterpillars at a prescribed diameter.

## 2. The score at a given diameter

Put $N=n-1$, $c=\Delta-2$ and $K=N-D$. A caterpillar has $K$ extra leaves attached to internal path vertices. The exact degree condition requires at least one attachment count equal to $c$ and no count greater than $c$. Thus precisely the following leaf counts are feasible:

$$
c\leq K\leq c(D-1)
\quad\Longleftrightarrow\quad
c\leq K\leq M,\qquad M=\left\lfloor\frac{c(N-1)}{c+1}\right\rfloor .
$$

These inequalities force $D\geq2$. Conversely, fill one position to $c$, then distribute the rest within the remaining capacities. Attaching leaves at internal vertices preserves diameter $D$ by the height bounds of Section 1. In particular $K=c$ is feasible since $N\geq c+2$.

Order the $D-1$ internal vertices from the two ends inwards, alternating left and right. With zero-based rank $j$, the eccentricity of the vertex at that position is $w_j=D-t_j$, where

$$
t_j=\lfloor j/2\rfloor+1,\qquad S(q)=\sum_{j<q}t_j=\left\lfloor\frac{(q+1)^2}{4}\right\rfloor .
$$

The path alone has score

$$
P(D)=2D+\frac12\sum_{j=0}^{D-2} w_j
=\frac{3D^2+12D+(D\bmod2)}8 .
$$

The first identity counts the two degree-one endpoints. For the second, substitute $S(D-1)=\lfloor D^2/4\rfloor$. Adding $k$ leaves to an internal vertex of eccentricity $w$ changes its contribution and introduces $k$ terms of size $w+1$. The net gain is $k+w A(k)$ with

$$
A(k)=k+\frac1{k+2}-\frac12.
$$

Since $A(0)=0$ and $A(k+1)-A(k)=1-1/((k+2)(k+3))$ is positive and increasing, the best allocation fills the first positions to capacity, with at most one partly filled position. To see this, first sort the counts in decreasing order. A swap of an inverted pair cannot lower the sum because the weights are nonincreasing. If an earlier position with count $a<c$ precedes a nonempty one with count $b\leq a$, transferring one leaf from the later to the earlier gains at least as much at the earlier position as is lost at the later one. Choose the first unfilled and last nonempty positions. The order is preserved and the process terminates since the sum of rank times count decreases at each transfer. The full first position remains full. Equivalently, the concentrated allocation maximizes every prefix sum of $A(k)$, and summation by parts gives the weighted inequality.

Write $K=qc+r$ with $0\leq r<c$. The largest caterpillar score at this diameter is therefore

$$
F(K)=P(D)+K+A(c)\big(qD-S(q)\big)+A(r)(D-t_q),\qquad D=N-K. \tag{1}
$$

When $r=0$ the last term vanishes, even if all internal positions are full. We may also use $r=c$ at the end of a block, since $S(q+1)=S(q)+t_q$. Both representations agree there.

Every feasible score is attained by a tree of the specified order and maximum degree. Conversely a global maximizer exists because the set of trees on a fixed set of $n$ vertices is finite and nonempty in this degree class. By Section 1 it is a caterpillar, so its score is bounded above by (1) at its own diameter. Thus the desired diameters are exactly $N-K$ for the global maximizers of (1).

## 3. Localization to two blocks

Set

$$
\alpha=1-\frac1{2(c+2)},\quad
\beta=\alpha\left(1+\frac1{4c}\right)-\frac38,\quad
\lambda=\alpha\left(N-\frac12\right)-\frac{3N}4-\frac12.
$$

In particular $\beta>1/8$. Define the quadratic

$$
H(K)=\frac{3N^2}8+\frac{3N}2+\lambda K-\beta K^2.
$$

For every feasible $K$,

$$
F(K)\leq H(K)+\tfrac18,\qquad
F(K)\geq H(K)\quad\text{if }2c\mid K. \tag{2}
$$

Indeed, $A(c)=\alpha c$, and $A(r)=r(1-1/(2(r+2)))\leq\alpha r$ for $0\leq r\leq c$. Direct subtraction gives

$$
\begin{aligned}
H(K)+\frac{D\bmod2}{8}-F(K)
&=\alpha\left(cS(q)+rt_q-\frac{K^2}{4c}-\frac K2\right)\\
&\qquad +(\alpha r-A(r))(D-t_q).
\end{aligned}
$$

The first parenthesis is $r(2c-r)/(4c)$ for even $q$ and $(c^2-r^2)/(4c)$ for odd $q$. Both are nonnegative. Also $q\leq D-1$ by feasibility, so $t_q\leq D$. When $2c$ divides $K$, take $q$ even and $r=0$. Both error terms vanish, proving (2).

Compute

$$
a=\min\left\{\left\lfloor\frac{M}{2c}\right\rfloor,
\max\left(0,\left\lfloor\frac{\lambda}{4c\beta}\right\rfloor\right)\right\}.
$$

**Every maximizer lies in $[2ac,(2a+2)c]$.** If a feasible $K<2ac$ exists then $J=2ac$ is feasible, $a>0$, and $2\beta J\leq\lambda$. Hence

$$
H(J)-H(K)=(J-K)(\lambda-2\beta J)+\beta(J-K)^2\geq\beta>\tfrac18.
$$

Equation (2) gives $F(J)>F(K)$. If $K>(2a+2)c$ is feasible, $J=(2a+2)c$ is feasible and the cap $\lfloor M/(2c)\rfloor$ is at least $a+1$. Thus the floor involving $\lambda$ determines $a$ after clipping at zero, and $\lambda\leq 2\beta J$. The same displayed identity again gives $H(J)-H(K)\geq\beta$. This excludes the right tail as well, with strict inequalities preserving all ties inside the interval.

## 4. Five candidates per block

Use $q=2a$ and $q=2a+1$. Skip a block with $qc>M$. Put $m=\min(c,M-qc)$ and write $B(r)$ for (1) with $K=qc+r$ and $0\leq r\leq m$. We use the closed block convention above. If $q=0$, only $r=c$ can be feasible, and this point is also the start of block 1. Thus block 0 may be skipped. For each remaining block every $r$ in this range is feasible.

Set

$$
X=N-qc,\quad s=t_q,\quad L=\frac X2-\frac52-2s-2qA(c),\quad T=2(X-s+2)>0.
$$

Here $s\leq X$ follows from feasibility at $K=qc$. Subtracting scores two apart cancels the parity term and gives, for $0\leq r\leq m-2$,

$$
g(r)=B(r+2)-B(r)=L-\frac{5r}2-\frac{T}{(r+2)(r+4)}. \tag{3}
$$

The same expression defines a strictly concave real function on $[0,\infty)$. Indeed the reciprocal product is $\tfrac12((r+2)^{-1}-(r+4)^{-1})$ and its second derivative is $(r+2)^{-3}-(r+4)^{-3}>0$.

Let $j$ be the largest integer $r$ in $[0,m-2]$ with $g(r)\geq0$, taking $j=0$ when none exists. In particular use $0$ when $m<2$. Retain

$$
\{0,1,j,j+1,j+2\}\cap[0,m]. \tag{4}
$$

If $r\geq2$ maximizes $B$, then $g(r-2)\geq0$, so $r\leq j+2$. If $r<j$, then $r$ is strictly between $r-2$ and $j$, where $g$ is nonnegative. Strict concavity implies $g(r)>0$, contradicting maximality. Thus (4) contains every block maximizer. This argument uses one function across both parity classes.

## 5. Why nine distinct candidates suffice

Write $q=2a$ for the first block and $g_q,g_{q+1}$ for the two expressions in (3). If we skip a block, there are at most five candidates. If the second block contains no nonnegative step, its list is contained in $\{0,1,2\}$ in local coordinates, giving at most eight in total.

Otherwise take any $0\leq r\leq m_{q+1}-2$ with $g_{q+1}(r)\geq0$, where $m_i=\min(c,M-ic)$ for a block present in the comparison. The first block is full, and $t_q=t_{q+1}$ since $q$ is even. Let $T'=2(N-(q+1)c-t_{q+1}+2)>0$. By (3) and $A(c)=c+1/(c+2)-1/2$,

$$
g_q(c-2)-g_{q+1}(r)
=4+\frac{5r}{2}+T'\left(\frac1{(r+2)(r+4)}-\frac1{c(c+2)}\right)
\geq4.
$$

Here $r+2\leq c$. Thus $c-2$ is a positive step and the last possible step in the first block. Its list includes $c$ in local coordinates. The second list always includes $0$, so the two lists share $K=(q+1)c$. Removing duplicates yields at most nine distinct candidates. This argument also works if block 0 is kept until the feasibility filter.

The bound is attained **for this list before score comparison**. At $n=94,\ \Delta=6$ it contains $K=8,9,\ldots,16$. Only $K=12$ wins, giving diameter $81$.

## 6. Explicit selection and ties

There is a direct algebraic form of $j$. For $m\geq2$ take the largest nonnegative real root $\rho$ of the cubic

$$
p(z)=(L-5z/2)(z+2)(z+4)-T.
$$

If there is no such root, use $j=0$. Otherwise take $b=\min(m-2,\lfloor\rho\rfloor)$ and use $j=b$ if $p(b)\geq0$, or $j=0$ if it is negative. This works because $p$ has the sign of $g$ on the nonnegative axis. Its nonnegative set there is empty or a closed interval, possibly a singleton, with finite right endpoint since $g$ tends to $-\infty$. If the clipped integer $b$ misses that interval, every earlier integer misses it too.

An exact integer implementation can avoid solving for roots. Locate the rightmost discrete maximum of $g$ on $[0,m-2]$ by binary search on the decreasing adjacent differences

$$
g(r+1)-g(r)=-\frac52+\frac{T(2r+7)}{(r+2)(r+3)(r+4)(r+5)}.
$$

If the peak is negative, use the empty-set convention. Otherwise binary-search the nonincreasing part starting at the peak for the last nonnegative value. Positive denominators can be cleared in both tests. Each binary search on at most $c$ positions halves the remaining interval at every step, using at most $\lfloor\log_2 c\rfloor+1$ sign tests. With at most one additional peak test per block this gives at most $4(\lfloor\log_2 c\rfloor+1)+2$ sign tests across both blocks. This counts the cutoff tests and excludes the final score comparisons and the bit cost of arithmetic. It does not require evaluating (1) along the search.

Replace each retained $r$ by $K=qc+r$, discard values outside $[c,M]$, and take the union. Compute (1) once for each of the at most nine distinct leaf counts. **Return $N-K$ for every count tying for the highest score.** Sections 3 and 4 prove that no maximizing diameter was lost, and Sections 1 and 2 show that every returned diameter has an actual maximizing tree.

For example, $n=36,\ \Delta=4$ gives two maximizing diameters, $31$ and $33$, both with score $516$. The block interiors matter as well. For $n=63,\ \Delta=8$ the unique maximizing diameter is $51$, coming from $K=11$ with $c=6$ and score $44139/28$.
