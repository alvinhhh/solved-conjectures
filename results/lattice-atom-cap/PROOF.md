# How far an enlarged atom cap lets one joint-tail bound fail

[Statement and sources](README.md) · [Refinement of the threshold grid](GRID.md) · [All grid sizes](LIBRARY.md)

## Coordinates and constraints

Take a mean-one law for $S$ on $\{1/k,2/k,\ldots,(2k-1)/k\}$. Put $T=kS-1$ and $x_t=k\Pr(T=t)$, so $\sum x_t=k$ and $\sum t x_t=k(k-1)$. Write $U_k$ for the uniform law on $\{0,\ldots,k-1\}$. At cap $c\ge1$ we require $0\le x_t\le c$ and impose the ordinary comparison $T\le_{\rm cx}2U_k$. Sometimes we impose the folded comparison as well. Explicitly for every convex $\varphi$ the tests are

$$
\begin{aligned}
\sum_t x_t\varphi(t)&\le\sum_{i<k}\varphi(2i),\\
\sum_t x_t\bigl(\varphi(B_t)+\varphi(t-B_t)\bigr)&\ge 2\sum_{i<k}\varphi(i),
\qquad B_t=(k-1)\mathbf1_{\{t\ge k\}} .
\end{aligned}
$$

All indices begin at zero. These are the **discrete** orders from [Chaudhary–Khandelwal, Proposition 3.3](https://arxiv.org/pdf/2610.24197v2#page=8). For actual sums of two standard uniforms, $kX$ and $kY$ have a.s. nonzero fractional parts adding to one. Thus $T=\lfloor kX\rfloor+\lfloor kY\rfloor$ is the sum of two discrete uniforms. Their joint probabilities multiplied by $k$ form a doubly stochastic matrix with antidiagonal sums $x_t$. Conversely, for such indices $I,J$, an independent uniform $R$ on $[0,1]$ gives the lift $X=(I+R)/k,\ Y=(J+1-R)/k$. This is the lattice correspondence from the same paper.

## Exact maximum

For $k\ge3$ consider the count-unit defect

$$
 F=k\bigl(\Pr(S\le 2/k)+\Pr(S\le 4/k)\bigr)-4
   =2x_0+2x_1+x_2+x_3-4.
$$

Every attainable law has $F\le0$. Indeed, for $S=X+Y$ the sum of the indicators of $S\le2/k$ and $S\le4/k$ is at most $\mathbf1_{\{X\le2/k\}}+\mathbf1_{\{Y\le2/k\}}$. This is [the authors' (3.2)](https://arxiv.org/pdf/2610.24197v2#page=7) applied to $2-S$ at $\eta=1-2/k$.

**Theorem.** Under the cap and ordinary order the maximum of $F$ is $\min(c-1,1/2)$. The same maximum holds with both orders when $k\ge4$. At $k=3$ with both orders it is zero.

For integer $t\ge0$ one has
$$
2(\mathbf1_{\{t<2\}}+\mathbf1_{\{t<4\}})
=(4-t)^++\mathbf1_{\{t=1\}}+\mathbf1_{\{t=3\}}
\le(5-t)^+ .
$$
Applying the ordinary test to the two hinges gives $2(F+4)\le6+x_1+x_3\le6+2c$ and $2(F+4)\le9$. Here the sums on the even grid are $4+2$ and $5+3+1$.

Let $e=\min(c-1,1/2)$. Take

$$
 x_1=x_3=1+e,\quad x_2=1-2e,\quad
 x_{2i}=1\quad(3\le i<k),
$$

and set all other coordinates to zero. This replaces the units at $0,2,4$ by a block of mass three and first moment six, preserving the affine constraints. It obeys the cap and has $F=e$. The ordinary right side minus left side is

$$
\begin{aligned}
&\tfrac{1+e}{2}\,[\varphi(0)+\varphi(2)-2\varphi(1)]
+\tfrac{1+e}{2}\,[\varphi(2)+\varphi(4)-2\varphi(3)]\\
&\qquad+\tfrac{1-e}{2}\,[\varphi(0)+\varphi(4)-2\varphi(2)]\ge0.
\end{aligned}
$$

For $k\ge4$ compare the folded first block directly to twice the units at $0,1,2$. Its surplus is

$$
 [\varphi(0)+\varphi(2)-2\varphi(1)]
 +(1+e)[\varphi(1)+\varphi(3)-2\varphi(2)]\ge0.
$$

Every remaining $2i$ splits into a pair of midpoint $i$, giving a nonnegative contribution. This proves the maximum for all the indicated sizes except the folded three-cell case.

The same obstruction can be written as a matrix price inequality. Put
$u_i=\mathbf1_{\{i=1\}}+(i-2)^+,\ v_t=\mathbf1_{\{t\in\{1,3\}\}}+(t-4)^+$. Since $u_i=i-2+2\mathbf1_{\{i<2\}}$ and $v_t=t-4+2(\mathbf1_{\{t<2\}}+\mathbf1_{\{t<4\}})$, we have $v_{i+j}\le u_i+u_j$. On the affine hull $\sum_t x_t v_t-2\sum_i u_i=2F$. This is how the Lean proof certifies failure for sums of continuous uniforms.

## The smallest grids

At $k=3$ the folded hinge $(t-1)^+$ gives $x_2+x_3+2x_4\ge2$, or $x_1+x_3\le2$ by the mean. The ordinary hinge $(2-t)^+$ and the mean give $2x_0+x_1=x_3+2x_4\le2$. Together these allow the symmetric matrix

$$
\begin{pmatrix}
x_0 & x_1/2 & z\\
x_1/2 & 1-(x_1+x_3)/2 & x_3/2\\
z & x_3/2 & x_4
\end{pmatrix},
\qquad z=1-x_0-x_1/2=1-x_4-x_3/2.
$$

It is nonnegative with every row sum one. The total mass identity gives the middle antidiagonal too. Hence both tests imply attainability here, and the centered block $(0,1,1,1,0)$ gives $F=0$.

For $k=2$ the mean forces $x_0=x_2$ and the symmetric matrix with diagonal $x_0$ and off-diagonal $x_1/2$ works. For $k=1$ only $S=1$ occurs. Consequently the smallest grid where cap $c>1$ fails is three under ordinary order and four under both comparisons. Sufficiency at cap one is [Corollary 3.2](https://arxiv.org/pdf/2610.24197v2#page=9).

## Positive masses and strict inequalities

For $c>1$, mix the displayed violating vector with a sufficiently small positive proportion of the counts of two independent discrete uniforms. The resulting vector has full support, all counts strictly below $c$, and $F$ still positive. All nontrivial ordinary hinge inequalities become strict, as do the folded ones when $k\ge4$. Indeed the independent matrix is the average over all permutation matrices and the reversal permutation, concentrated at $T=k-1$, is strict for every interior hinge of each family. These mixtures approach the maximum.

A full-support maximizer for ordinary order ($k\ge3$), also satisfying folded order for $k\ge4$, exists exactly for $1\le c<3/2$. For $c\ge3/2$, equality in the bound using $(5-t)^+$ forces $x_0=x_2=x_4=0$. For $c<3/2$, replace the first five coordinates by

$$ (s,c,3-2c-2s,c,s) $$

for small $s>0$. This is a contraction of the even units at $0,2,4$. Move total amounts $c,c,2-c-2s$ to the midpoints of $(0,2),(2,4),(0,4)$ respectively, drawing half of each amount from each endpoint. Then, for $i=2,\dots,k-2$, move a small equal amount from $2i$ and $2i+2$ to $2i+1$. Choose the latter amounts much smaller than $s$. All coordinates are now positive and within the cap. These moves preserve ordinary order and $F=c-1$. For $k\ge4$ the unperturbed witness is strict for every folded hinge with index $1,\ldots,k-2$. The displayed block gives strict surplus at 1 and 2, and the split of $2i$ straddles $i$ strictly for $3\le i\le k-2$. The finitely many inequalities persist for small perturbations, and they suffice by Proposition 3.3.
