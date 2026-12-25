# Two sharp thresholds with mixed jump directions

[Projection test](PROJECTIONS.md) · [Weighted independent copies](PROOF.md)

[Liu and Mao, Proposition 14, pp. 39–40](https://arxiv.org/pdf/2609.25452v2#page=39) give the two opposite spectral tests for arbitrary stable jump directions when the index lies between zero and one. Here we evaluate those tests in a family where their two comparisons have different sharp thresholds in every dimension. It also gives examples of the unrestricted criterion with dependent components and infinite variation.

## The family

Let $n\ge2$, $0<\alpha<1$, $K\ge0$ and $c>0$. Add two independent Lévy vectors with no uncompensated drift.

* The first has independent positive stable coordinates, each with jump tail $K s^{-\alpha}$ for $s>0$ (zero when $K=0$).
* The second is isotropic symmetric $\alpha$-stable, normalized to have positive jump tail $c s^{-\alpha}$ in each unit direction.

For an explicit construction of the second measure, take the product of uniform probability on the unit sphere and $\alpha r^{-1-\alpha}\,dr$ on positive radii, scaled by $c/\mathbb E[(U_1)_+^\alpha]$ for uniform direction $U$, and push it forward by $(r,U)\mapsto rU$. Integrating in $r$ proves the stated normalization. With the paper's radial density $r^{-1-\alpha}$, the spectral measure of the sum is $\alpha K\sum_i\delta_{e_i}+\alpha c\,\mathcal L(U)/\mathbb E[(U_1)_+^\alpha]$. This measure charges every open orthant, and simultaneous jumps give dependence. Both measures have integrable small jumps.

For a probability vector $w$, write $q=\sum_iw_i^2$ and $M=\sum_iw_i^\alpha$. The projected positive and reflected negative jump tails are
$$
 P_w(s)=s^{-\alpha}(K M+cq^{\alpha/2}),\qquad
 N_w(s)=s^{-\alpha}cq^{\alpha/2}.
$$
In the [projection criterion](PROJECTIONS.md) the limiting drift is zero for every $w$. The negative tail already has the required order since the square sum increases with concentration. It remains to compare the displayed positive coefficients.

**Result.** Uniformly over positive times the two necessary and sufficient conditions are
$$
\begin{array}{ll}
\text{(4) first component versus every convex combination}
 & K/c\ \ge A_\alpha=\displaystyle\frac{1-2^{-\alpha/2}}{2^{1-\alpha}-1},\\[6pt]
\text{(5) every majorization comparison}
 & K/c\ \ge S_\alpha=\displaystyle\frac{2^{(\alpha-2)/2}}{1-\alpha}.
\end{array}
$$
One has $0<A_\alpha<S_\alpha$. Both thresholds already occur for comparisons involving only two coordinates.

## All comparable pairs

On the positive simplex compare partial derivatives of $K M+cq^{\alpha/2}$ at two coordinates $u>v$. Dividing their difference by $\alpha(u-v)$ gives
$$
 cq^{(\alpha-2)/2}-K\frac{v^{\alpha-1}-u^{\alpha-1}}{u-v}.
$$
Schur concavity is equivalent to this expression being nonpositive for all such pairs. Indeed this sign is necessary along infinitesimal transfers from the larger coordinate to the smaller. It is sufficient by integration along equalizing transfers, the finite transfer description of majorization and continuity up to the boundary.

The quotient on the right equals $1-\alpha$ times the average of $x^{\alpha-2}$ over $[v,u]$. Convexity and the negative exponent give the lower bound
$$
 (1-\alpha)((u+v)/2)^{\alpha-2}\ \ge\
 (1-\alpha)(q/2)^{(\alpha-2)/2},
$$
since $(u+v)^2\le 2q$. Hence $K/c\ge S_\alpha$ suffices. For necessity take $u+v=1$ and let $u,v$ approach $1/2$ from opposite sides. All other coordinates are zero throughout this two-dimensional face. The quotient bound becomes exact in the limit.

## One coordinate versus an average

Here the required inequality is $(K/c)(M-1)\ge 1-q^{\alpha/2}$. Equality of positive tails for the balanced binary vector forces the lower bound $A_\alpha$. We show this value suffices.

When $q\le1/2$, choose index $i$ with probability $w_i$, ignoring zero weights. Jensen's inequality for $x^{\alpha-1}$ gives $M\ge q^{\alpha-1}$. Put $x=-\log q\ge\log2$. Then
$$
 \frac{1-q^{\alpha/2}}{M-1}
 \le \frac{1-e^{-\alpha x/2}}{e^{(1-\alpha)x}-1}
 \le A_\alpha.
$$
For the last step divide numerator and denominator by $x$. The former quotient decreases strictly and the latter increases strictly by concavity and convexity respectively.

For the other range put $D=2^{1-\alpha}-1$. We first prove
$$
 M-1\ge 2D(1-q). \tag{M}
$$
In the binary case write the coordinates as $(1\pm t)/2$, $0\le t\le1$. For $t<1$ the binomial expansion gives
$$
 M=2^{1-\alpha}\left(1-\sum_{j\ge1}b_jt^{2j}\right),
 \qquad b_j=-\binom{\alpha}{2j}>0 .
$$
Taking $t\uparrow1$ and using monotone convergence gives $2^{1-\alpha}\sum b_j=D$. Since $t^{2j}\le t^2$, this yields $M-1\ge D(1-t^2)=2D(1-q)$, including the endpoint by continuity.

For any number of coordinates merge two positive weights $u,v$ into $r=u+v$. The reduction in $M$ is
$$
 u^\alpha+v^\alpha-r^\alpha
 \ge 4D r^\alpha(u/r)(v/r)\ \ge 4Duv
$$
by the binary result and $0<r\le1$. The reduction in $2D(1-q)$ is exactly $4Duv$. Iterating to one coordinate proves (M).

For $q\ge1/2$ the chord bound from concavity of $q^{\alpha/2}$ gives
$$
 1-q^{\alpha/2}\le 2(1-2^{-\alpha/2})(1-q)\le A_\alpha(M-1).
$$
This proves the first comparison. At its threshold the positive coefficients agree only at vertices and at permutations of $(1/2,1/2,0,\ldots,0)$, by strict monotonicity in $x$ for $q<1/2$, equality in Jensen's inequality for $q=1/2$ and strictness of the chord bound for $1/2<q<1$. For the balanced pair the negative tails still differ.

Finally $2^{1-\alpha}-1>(1-\alpha)\log2$ and $1-2^{-\alpha/2}<(\alpha/2)\log2$. Thus $A_\alpha<\alpha/(2(1-\alpha))< S_\alpha$.

## Infinite variation without changing either threshold

Add an independent vector whose coordinates are independent copies of a single scalar Lévy process with zero Gaussian part, a common drift and inverted tails $h_+(u)=2u$, $h_-(u)=u^2/(1+u)$ from the [main proof](PROOF.md). These coordinates have infinite variation. The added positive projected tail is $2/s$ for every probability vector. The added negative projected tail has the required order by convexity. Thus every failure of the positive-tail test above remains a failure. Where the original comparison holds it is preserved by independence and the main theorem. The largest rate is now $H(b)-H(a)$ for each comparable pair that passes the original test, where $a=e_1$ for the one-coordinate comparison. To see the drift contribution explicitly, put $M_w=\sum_i w_i^\alpha$ and $J_R(w)=\sum_{w_i>0}w_i\log(1+R/w_i)$. The total clipped drift difference at radius $R$ is
$$
 \frac{K R^{1-\alpha}}{1-\alpha}(M_b-M_a)
 + H(b)-H(a)+J_R(b)-J_R(a).
$$
The first term integrates the signed stable tails from zero using the zero uncompensated drift. The other terms follow from formula (4) of the [main proof](PROOF.md) with signed tail $1/s+1/(1+s)$. By (P) of the [projection test](PROJECTIONS.md), the infimum is the limit as $R\downarrow0$. Only the entropy difference remains.
