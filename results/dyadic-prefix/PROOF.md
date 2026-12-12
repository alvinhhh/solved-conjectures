# A lower bound from two consecutive atoms

[Question and scope](README.md) · [Formal theorem](../../lean/DyadicAnswer.lean) · [Exact checks](verify.py)

**Priority correction, 12 December 2026.** [SCOPE’s earlier proof](https://github.com/SCOPE-Science/SCOPE2026/blob/23961eb19f155030e6d50064867c7a68d2cf9ba4/2026/10/12/resolution-of-the-dyadic-permutation-quantization-conjecture--f62919d32f58/RESULT.md) resolves Conjecture 1.5. The [same argument](README.md) includes $n=k+1$.

Let $k\ge2$. Put mass $p_j=2^{-j}$ at each integer $j\ge k$. On $1,\ldots,k-1$ put a permutation of $2^{-1},\ldots,2^{-(k-1)}$. Minimize
$$
L(A)=\sum_{j=1}^\infty p_j\min_{a\in A}(j-a)^2
$$
over nonempty sets of at most $n$ real numbers.

**Theorem.** For $n\ge k+1$, every optimum, written $a_1<\cdots<a_n$, satisfies $a_j=j$ for $1\le j\le n-3$. This proves [Conjecture 1.5](https://arxiv.org/html/2305.02372v1), which assumes $n\ge k+2$.

## 1. A competitor independent of the permutation

Use the first $n-2$ atoms as their own representatives. Assign $n-1,n$ to their common mean $n-1+1/3$, and assign the infinite tail from $n+1$ to its mean $n+2$. Both of these last cells lie entirely in the unchanged part of the distribution. Writing $u=2^{-n}$, the pair costs $2u/9+4u/9=2u/3$. The tail has mass $u$ and conditional variance $2$, so the error of the nearest-center rule is at most
$$
D=\frac83 u.
$$
The moment calculation uses $\sum_{i\ge0}2^{-i}(1,i,i^2)=(2,2,6)$, obtained by differentiating the geometric series.

## 2. What one shared representative would cost

Fix $j\le n-3$. Each of $j,j+1$ lies among the first $n-2$ positions. Their two mass exponents are **distinct integers at most $n-2$**. Indeed all moved positions and their exponents are at most $k-1\le n-2$, and the others are unchanged. Thus both masses are at least $4u$ and one is at least $8u$.

For positive weights $A,B$ at consecutive sites, minimizing their joint squared error over a single representative gives $AB/(A+B)$ by completing the square. This value increases in both weights. If a single representative served $j,j+1$, just those two atoms would contribute at least
$$
\frac{(4u)(8u)}{4u+8u}=D.
$$
Some larger atom lies outside any finite set of representatives, and it has positive mass and strictly positive error. The total would therefore exceed $D$. The strict remainder matters when the two exponents are exactly $n-2,n-3$.

## 3. From nearest cells to the initial means

Choose a nearest representative for each atom, breaking ties arbitrarily. The selected indices are nondecreasing. Indeed, if $i<j$ were assigned to $b>a$ in that order, the cost of assigning $i$ to $b$ and $j$ to $a$, without weights, would exceed the swapped sum by $2(j-i)(b-a)>0$. This contradicts the two individual nearest-distance comparisons.

Every slot of an optimal code must be used. Otherwise move the unused slot to any atom with positive error. The previously chosen slot for each atom is still available and that atom strictly improves. This also excludes repeated coordinates in an optimal tuple with $n$ slots.

Consequently the chosen indices start at $1$ and increase by at most one at each step. Section 2 forces them to increase at each of the first $n-3$ steps. The first $n-3$ cells are singletons. A singleton cell at $j$ has representative $j$, since moving that representative to $j$ could only benefit the assigned atoms, with strict improvement unless it was there already. This proves the theorem.

## Existence for arbitrary positive prefixes

The above distortion is finite because the dyadic tail has finite second moment. For completeness, the following compactness argument in the [Lean development](../../lean/DyadicExistence.lean) works for any strictly positive prefix followed by the same tail.

Choose $R>0$ so large that $p_1(1+R)^2>L(\{1\})$. For $n$ parameters $v_i\in[0,1]$, replace the distance squared from $j$ to the $i$th representative by
$$
\left(j-\frac1{\max(v_i,1/(2j+R))}\right)^2.
$$
The nearest of these modified errors is continuous and bounded above by $(j+R)^2$. Uniform convergence gives a continuous total error on a compact cube. Its minimum is at most the distortion of every real code. To see this, first project representatives below $1$ to $1$, then encode each remaining $a$ by $1/a$. The modification caps each representative at $2j+R$ for the atom $j$, which only moves it closer if the cap is active.

At a minimizer the first atom's error is strictly less than $(1+R)^2$. Hence some parameter encodes a finite representative $a<2+R$. For every $j\ge1$, this representative already gives squared distance at most $(j+R)^2$. Therefore any other parameter whose representative has been capped at $2j+R$ cannot improve the nearest error. Undo all caps and replace zero parameters by a copy of the finite representative, or by $0$. The real code has error at most the minimum on the cube, so it is optimal. The preceding slot argument gives $n$ distinct values, which can be sorted.

## Why the exact checker only needs finitely many cuts

This section explains the [separate diagnostic computation](verify.py). The proof of the theorem does not depend on the computation.

A minimizing partition consists of consecutive cells. Each is served by its conditional mean, by completing the square. Conversely the cost of any such assignment bounds the nearest-representative optimum from above. Thus minimizing partition costs gives the same value as minimizing nearest distances. All cells are nonempty.

Suppose the remaining support starts at $a$ and at least two representatives remain. Write $M=\max(a,k)$ and $B=M+3$. The mean of $a,\ldots,B$ is strictly less than $M+1$. The four terms from $M$ have weighted deviations from $M+1$, in units of $p_M$, summing to $-1+0+1/4+2/8<0$, and earlier terms only decrease the sum. Thus the cost of $B$ alone at this mean exceeds $4p_B$. A first cell reaching $B$ or farther costs strictly more than the minimal cost of $a,\ldots,B-1$ plus $4p_B$. But $4p_B$ is exactly the cost of assigning the entire tail from $B$ to its mean $B+1$. Two representatives can achieve that competing bound.

Every minimizing first cell therefore ends before $B$. The checker tries all next starts $a<b\le B$, retaining all ties, and uses the exact full tail for the last cell. For $a\ge k$ only lengths $1,2,3$ need consideration, and a translation and mass rescaling reuse the same geometric calculation. No infinite tail is discarded.

[Additional written results on sharpness and arbitrary prefixes](EXTENSION.md)
