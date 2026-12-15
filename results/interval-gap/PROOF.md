# Two incompatible bounds on a Voronoi cut

[Question and sources](README.md) · [Formal theorem](../../lean/GapAnswer.lean)

Let $L=b-a$, $R=d-c$, $\alpha=p/L$ and $\beta=(1-p)/R$. All four numbers are positive. The gap width $c-b$ will never need a quantitative lower bound.

For an interval of length $A$ and midpoint $m$, assigning the whole interval to a center $w$ costs, before multiplication by the density,

$$
\int_{m-A/2}^{m+A/2}(x-w)^2\,dx=\frac{A^3}{12}+A(w-m)^2.
$$

An optimum also minimizes cost for its **fixed** nearest-center assignment. Otherwise keeping that assignment while moving the centers would reduce cost, and reassigning to nearest centers could only improve it further. Thus each cell of positive mass has its center at its mean. Every center in an optimal set has positive cell mass. An unused center could be placed at an interior point of the support away from the other finitely many centers, strictly improving a neighborhood. Distinct centers tie only on a null set.

In particular, a center in the open gap must serve positive lengths on both sides. Two centers in the gap cannot coexist, since their midpoint would separate them inside the gap. The formal argument allows zero lengths at the outset by clipping each cut to its interval.

## A bound for an outer cell

Measure distance $x$ from an inner endpoint into a support interval of length $A$. Suppose a gap center at coordinate $-h<0$ serves $[0,s]$, and one outer center serves $[s,A]$ with $s<A$. Its coordinate is $(s+A)/2$. If $s>0$, the bisector condition gives

$$
2s=-h+\frac{s+A}{2},\qquad s+2h=A-2s.
$$

Hence the first moment about the gap center, doubled and before weighting, satisfies

$$
s(s+2h)=s(A-2s)=\frac{A^2}{8}-2(s-A/4)^2\le\frac{A^2}{8}.
$$

The bound also holds for $s=0$.

## What the pair forces

Suppose an optimal pair contains a gap center $z$. By reflection take the other center to its right. All of $[a,b]$ goes to $z$, as does the initial length $r$ of $[c,d]$. The rest of the right interval has positive length. Balancing the two first moments at $z$ and using the outer-cell bound on the right gives

$$
\alpha L^2 < \alpha L(L+2(z-b))
 = \beta r(r+2(c-z))\le \frac{\beta R^2}{8}. \tag{1}
$$

The error on the left alone exceeds $\alpha L^3/3$, since $z>b$. One midpoint on each side has total error at most $(\alpha L^3+\beta R^3)/12$. Thus

$$
\alpha L^3 < \frac{\beta R^3}{3}. \tag{2}
$$

These estimates come from different features of the pair. Its centroid controls a first moment, while comparison with a competing pair controls the distortion.

## Why the triple cannot exist

Suppose an optimal triple has one center in each support interval and a center $w$ in the gap. Let $s$ and $t$ be the lengths it serves from the inner ends of the left and right intervals. The left outer center serves the remaining length $L-s>0$. Applying the outer-cell bound on the **left** and then (1) gives

$$
\beta t^2\le \beta t(t+2(c-w))
=\alpha s(s+2(w-b))\le \frac{\alpha L^2}{8}<\frac{\beta R^2}{64}.
$$

In particular $t<R/8$. But the right outer center has to cover length $R-t$. One midpoint on the left and the midpoints of two equal halves on the right give a competing triple. If $V_3$ is the optimal error, (2) gives

$$
\frac{\beta(R-t)^3}{12} \le V_3
\le\frac{\alpha L^3}{12}+\frac{\beta R^3}{48}
<\frac{7\beta R^3}{144}.
$$

Consequently $(R-t)^3<7R^3/12$. Since $(7/8)^3-7/12=133/1536>0$, this requires $t>R/8$, a contradiction.

Reflection exchanges both lengths and both densities and preserves every squared distance. This finishes the other orientation. The proof makes no identification between $z$ and $w$, and neither competing code needs to induce its proposed assignment.
