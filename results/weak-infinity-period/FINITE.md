# Exact weak catenary degrees for two generators

[Infinity case for arbitrary generating lists](README.md) · [Lean obstruction](../../lean/WeakRealAnswer.lean) · [Exact tests](check_finite.py)

For coprime integers $2\le a<b$, consider the factorizations of $x$ in $\langle a,b\rangle$. For **every finite real $p>1$**, the weak $p$-catenary degree tends to $b$, yet it increases arbitrarily late at every fixed positive shift. In particular it is never eventually periodic. The weights at $p=\infty$ behave differently. This section also gives the exact value on every two-generator fiber and the first asymptotic correction on each residue class.

Use the lengths of [Cyrusian, Domat, Ren and Ward, p. 5](https://vadim.sdsu.edu/reu/2023-3.pdf#page=5) and the weak weight on [pp. 15–16](https://vadim.sdsu.edu/reu/2023-3.pdf#page=15). Thus $F(u,v)=(u^p+v^p)^{1/p}$ for finite $p>1$ and $F(u,v)=\max(u,v)$ for $p=\infty$. For $0<p\le1$ the source uses $u^p+v^p$ without taking the root. At $p=0$ it counts nonzero coordinates.

For vertices $z,z'$ in a fiber put

$$w(z,z')=\max(F(z),F(z'))-F(z\wedge z'),$$

where the meet is the coordinatewise minimum. Write $c_p(x)$ for the least nonnegative threshold at which the edges of weight at most that threshold connect the fiber. It is zero on empty and singleton fibers. This is the asymptotic question of [Remark 4](https://vadim.sdsu.edu/reu/2023-3.pdf#page=19) and [§2.7](https://vadim.sdsu.edu/reu/2023-3.pdf#page=31).

## A direct obstruction

For $1<p<\infty$ look at $x_k=abk+b$. Coprimality gives the full fiber

$$ (bm,1+a(k-m)),\qquad 0\le m\le k.$$

Every consecutive edge has weight strictly below $b$. In fact, given the common minimum $(u,v)$, the endpoints are $(u+b,v)$ and $(u,v+a)$, with $v\ge1$. The first increment is strictly less than $b$ by strictness in the triangle inequality for nonparallel vectors. The second is at most $a$.

No common $C<b$ connects all these fibers. Every edge out of $(b(k+1),1)$ at level $k+1$ has meet bounded by $(bk,1)$. Connectivity would imply

$$ F(b(k+1),1)\le F(bk,1)+C.$$

Iterating gives $bk\le F(bk,1)\le1+kC$, a contradiction for large $k$.

Given integers $N\ge0,T>0$, choose $C<b$ connecting the finitely many levels through $k=N+T$. If connectivity at $C$ propagated from $x$ to $x+T$ for every $x\ge N$, it would propagate from $x_{k-T}$ to $x_k$ for $k>N+T$ by $ab$ applications. Induction contradicts the preceding paragraph. Thus some $x\ge N$ satisfies $c_p(x)\le C<c_p(x+T)$. We can take $N$ above the Frobenius number so both inputs belong to the semigroup.

## The exact formula

Write $r$ for the residue in $[0,b)$ satisfying $ar\equiv x\pmod b$ and $s$ for the residue in $[0,a)$ satisfying $bs\equiv x\pmod a$. Then $k=(x-ar-bs)/(ab)$ is an integer. If $k\ge0$ the complete fiber in order is

$$z_j=(r+bj,s+a(k-j)),\qquad 0\le j\le k.$$

Indeed the congruences force the two coordinates to equal their residues plus nonnegative multiples of $b$ and $a$ respectively, and the two multipliers sum to $k$. There are no vertices if $k<0$. Assume $k\ge1$ below.

For $1<p\le\infty$ define $D_h(u,v)=F(u+h,v)-F(u,v)$. Then

$$\boxed{c_p(x)=\max\{D_b(r+b(k-1),s),\ D_a(s+a(k-1),r)\}.}$$

The first term is necessary for any edge leaving $z_k$, and the second for any edge leaving $z_0$. For sufficiency, $D_h$ is nondecreasing in its first argument and nonincreasing in its second. For finite $p>1$ integrate the derivative in the first coordinate,

$$\partial_1 F(t,v)=(1+(v/t)^p)^{-(p-1)/p}\qquad(t>0),$$

over $u\le t\le u+h$. The endpoint $t=0$ is harmless by continuity of $F$ and boundedness of the derivative. For $p=\infty$ use $D_h(u,v)=\min(h,\max(0,u+h-v))$. On the consecutive edges the horizontal increment is therefore largest on the last edge, and the vertical increment largest on the first. This chain attains the displayed maximum.

For $0\le p\le1$ write $f(t)=t^p$ for $p>0$ and $f(t)=\mathbf1_{t>0}$ for $p=0$. Under the source's additive length convention,

$$c_p(x)=\max\{f(r+b)-f(r),\ f(s+a)-f(s)\}.$$

In fact the horizontal difference for any edge from $z_0$ is at least the first term and the vertical difference for any edge from $z_k$ at least the second. Along the consecutive chain these are the largest differences by decreasing increments of $f$. Thus $ab$ is an eventual period in this range.

## Limit and first correction

For $1<p<\infty$, the two terms of the first formula converge to $b$ and $a$ respectively as $x$ increases. This follows from the derivative formula and the finitely many possible $r,s$. The horizontal term eventually wins. With $U=(x-bs)/a$, it is exactly $b$ when $s=0$. For each fixed $s>0$,

$$ b-c_p(x) \sim \frac{b(p-1)(as)^p}{p\,x^p}.$$

Indeed the deficit is the integral from $U-b$ to $U$ of $1-(1+(s/t)^p)^{-(p-1)/p}$. This integrand is asymptotic to $(p-1)s^p/(pt^p)$ uniformly on that interval, since $t/(x/a)\to1$ uniformly there. For $p=\infty$ the exact formula gives the constant $b$ for all sufficiently large $x$.

## Verification

The formal part covers the direct obstruction for every real $1<p<\infty$. [WeakRealNorm](../../lean/WeakRealNorm.lean) proves the strict consecutive bound. [WeakRealFiber](../../lean/WeakRealFiber.lean) treats connectivity by cuts, the coordinates and the corner obstruction. A predicate constant on every edge is constant on the whole fiber exactly when the graph is connected, since a component supplies a separating predicate otherwise. [WeakRealAnswer](../../lean/WeakRealAnswer.lean) proves `WeakReal.obstruction` without assuming a degree function and `WeakReal.increase` for every function attaining the least nonnegative connecting thresholds. Those minima exist since the fibers are finite. The exact formulas and asymptotic estimates above are written additions.

The [checker](check_finite.py) uses full graphs, exact radical comparisons and minimum spanning trees. With the [pinned Lean setup](../../lean/README.md), run from the repository root.

```sh
(cd lean && lake env python3 -B check.py WeakRealAnswer)
python3 -B results/weak-infinity-period/check_finite.py
```
