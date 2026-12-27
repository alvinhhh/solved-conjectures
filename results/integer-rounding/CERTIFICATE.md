# Logarithmic excess is necessary for the absolute-error test

The [nearest-integer algorithm](PROOF.md) accepts a scale when the sum of the absolute rounding errors is strictly less than the scale. The logarithm in its bound is necessary for this test. The [lower bound for arbitrary integer representations](LOWER.md) is a separate result.

Write $d(u)=\operatorname{dist}(u,\mathbb Z)$.
For every fixed $c<1/\pi^2$ and all sufficiently large $n$, one can
deterministically construct in polynomial time rational $w_i\ge1$ with
\[
 \sum_{i=1}^n d(tw_i)\ge t\qquad(0\le t\le n/4+c\log n).
\]
Logs are natural unless marked. Together with the uniform-sum upper bound
this gives the order of the excess for this certificate. The inputs are rational weight vectors. No promise about an associated quota or non-nullity is imposed here.

Choose a positive rational $b$ with $c\log 2<b<(\log 2)/\pi^2$ and set
$T=\lceil n/4\rceil+\lfloor b\lfloor\log_2 n\rfloor\rfloor$, $x=T-t$.
Fix rational $0<\alpha<1$ and integer $R>1$ such that
$b/\log 2<\alpha(1-1/R)/\pi^2$. Reserve $M=\lfloor\eta n\rfloor$
weights for the construction below, with a sufficiently small fixed
rational $\eta>0$.

## A one-sided estimate and a rational LP

If $X\ge0$ has finite support and mean $m$, then
\[
 \max_{1\le f\le R}|\mathbb E e^{2\pi i fX}|
 \ge \exp[-\pi^2 m/(1-1/R)].
\]
Indeed the characteristic function $F$ is analytic and bounded by one in
the upper half-plane. If the maximum is $s$, then for $y>0$
\[
 -2\pi my\le\log F(iy)\le
 \frac{2\log s}{\pi}\int_1^R\frac{y\,du}{u^2+y^2}.
\]
The first step is Jensen's inequality applied to the exponential. Since $F(0)=1$ and $F$ is entire, $s>0$. For the second, map the disk to the half-plane
by $iy(1+z)/(1-z)$ and apply the submean inequality to
$\max(\log|F|,\log s)$ at zero, taking the boundary limit. This truncated logarithm is bounded, and both reflected intervals contribute by the symmetry of the modulus. Divide by $y$ and let $y\downarrow0$.

Use the grid $f=1+(R-1)j/M$ for $0\le j\le M$ and phases
$\theta=r/(2M)$ for $0\le r<2M$. Put
$g_x(f,\theta)=d(\theta-fx)-1/4$. Maximize $B$ over grid masses
$0\le p_{f,\theta}\le1$, $\sum p=M$, subject to
\[
 \sum p_{f,\theta}g_x(f,\theta)+\alpha x\ge B
\]
on the mesh of step $1/(RM)$ in $[0,T]$. Between nodes the loss is
at most two by Lipschitz continuity.

For every $\beta<\alpha(1-1/R)/\pi^2$ positive, $B\ge\beta\log M$
eventually. By finite minimax it suffices to beat this target in
expectation for each law of $X$ on the mesh. If $\alpha m\ge\beta\log M$,
put mass $1/2$ at every phase of one frequency. Opposite phases cancel.
Otherwise round a maximizing frequency to the grid, losing at most
$2\pi(R-1)m/M$ in modulus. At that frequency use phase density
$M(1-\cos(2\pi(\theta-a)))$. Optimizing $a$ gives expected centered
payoff $M|F(f)|/\pi^2$, since the first cosine coefficient of $d$ is
$-2/\pi^2$. Move each phase to its neighboring mesh points with linear
interpolation on the circle. Each resulting mass is at most one
(density at most $2M$, hat integral $1/(2M)$), and the loss is at most
$1/2$ by Lipschitz continuity. The estimate above gives a positive power
of $M$ minus $O_R(1+\log M)$, as required. More explicitly, with $\lambda=\pi^2\beta/(\alpha(1-1/R))<1$, the continuous gain exceeds $M^{1-\lambda}/\pi^2$ in the small-mean case, whereas discretizing loses $O_R(1+\log M)$. Only the rational LP on the mesh needs to be computed.

### Shortcut if only the order is needed

For $c<1/(2\pi^2)$ choose $b,\alpha,R,\beta$ with
$b/\log 2<\beta<\alpha(1-1/R)/(2\pi^2)$. Take
$Q=\lfloor\sqrt{\eta n/16}\rfloor$, $K=16Q$, $M=QK$ instead.
Use $Q$ frequencies $1+(R-1)j/Q$ for $0\le j<Q$, each with mass $K$
on $2K$ equally spaced phases with individual masses in $[1/4,3/4]$.
The same LP argument works. Keep all frequencies uniform except one,
where the density is $K(1-\tfrac12\cos(2\pi(\theta-a)))$. The payoff
before interpolation is now $K|F(f)|/(2\pi^2)$, still a positive power
of $M$ minus $O_R(1+\log M)$ in the small-mean case since $K=4\sqrt M$
and the frequency mesh is $(R-1)/Q$.

At each frequency split the ordered phase masses into consecutive units,
splitting atoms as needed. Replace each unit by its barycenter. Each
unit spans at most $5/(2K)$ since every interior atom weighs at least
$1/4$. Only units straddling a kink can incur any error, at most two
per frequency for each $x$. The total error is at most $5Q/K$.
Skip to the conversion $w=(\lceil Tf\rceil+\theta)/T$ below.

## Rounding the grid masses

We can replace $p$ by exactly $M$ unit atoms with error
$O_R((1+x)^{23/24})$ in the sum, simultaneously on $[0,T]$.
Here are details to ensure this step costs no logarithmic factor.

Partition the unit square with coordinates $((f-1)/(R-1),\theta)$ into
rectangles of widths $h^{3/2},h$, for $h=4^{-k}$. Assign boundary points
consistently, including the right edge in the last column. Start at
$h<1/(2M)$ just below that threshold, so each cell has at most one
point. Work up to $h=1$. Within each cell keep integral entries fixed
and round the fractional ones to a random vertex of their box preserving
the sums against $1,f,\theta$, with expectation equal to the old vector.
This is a convex decomposition in the box intersected with those three
equalities. At most three entries remain fractional per cell, hence at
most $32\cdot3$ enter any cell. Choices are independent across cells
conditional on the preceding levels. At the end round the last at most
three fractional entries preserving the integer total, at cost $O(1)$.

At one level the change $D(x)$ is a sum of independent centered cell
terms. A term vanishes wherever $g_x$ is affine throughout its cell.
Writing $u=1+x$, each term is bounded by $O_R(\min(1,h+uh^{3/2}))$
by mass preservation. At most $O_R(h^{-3/2}(1+u\sqrt h))$ cells can
meet kink lines $\theta-fx\in\frac12\mathbb Z$. In each column these
lines sweep only $O_R(1+xh^{3/2})$ half-integer levels, and the union
of affected rows is $O_R(1+x\sqrt h)$ (use all $1/h$ rows if
$xh^{3/2}\ge1$). Thus the sum of squared bounds is
\[
 O_R\big(\min(h^{-5/2},h^{1/2}u^2)\big)
 =O_R(h^{1/4}u^{11/6}).
\]
Indeed for $u\le h^{-3/2}$ use
$h^{1/2}(1+u\sqrt h)^3=O(h^{1/2}u^2)$, and otherwise count all cells.
The last bound interpolates the two with weights $1/12,11/12$.

The 48th moment is bounded by a constant times the 24th power of the
sum of squared bounds, by expansion since singleton terms vanish. For a term with distinct cell indices and multiplicities $e_1,\ldots,e_j\ge2$ this follows by bounding each sum of $e_i$th powers of cell bounds by the sum of their squares raised to $e_i/2$. There are a bounded number of multiplicity patterns.
Consequently the expected value of
\[
 \sum_{z\in h^3\mathbb Z\cap[0,T]} D(z)^{48}/(1+z)^{46}
\]
is $O_R(h^6\sum_z(1+z)^{-2})=O_R(h^3)$. Choose the cells successively
to minimize conditional expectation. This gives
$|D(z)|=O_R(h^{1/16}(1+z)^{23/24})$. The Lipschitz constant of $D$
is $O_R(h^{-5/2})$ by the count of changed entries, so interpolation
adds $O_R(\sqrt h)$. Sum the geometric series over levels.

All choices are rational and polynomial time. The LP and meshes have
polynomial size. Local vertex enumeration and decomposition have bounded
dimension, and moments through degree 48 combine by binomial expansion.
For bit sizes, denominators of the new entries divide a common product
of child denominators times a cleared basis determinant of polynomial
bit size per cell. The tree has polynomial size. Conditional expectations
use products over independent cells and fixed powers, also of polynomial
bit size.

For each retained atom take $w=(\lceil Tf\rceil+\theta)/T$. Then
$d(tw)=d(\theta-wx)$ and $0\le w-f\le2/T$. The reserved weights therefore
contribute at least
\[
 M/4+\beta\log M-(\alpha+2M/T)x-O_R((1+x)^{23/24}).
\]

## The remaining progression

Take $N=n-M$ weights $1+j/(2T)$, $0\le j<N$, and write $S_N$ for their sum of distances after scaling by $t$. We first prove two elementary estimates, using only $N\le4T$ and $2\lfloor N/4\rfloor\ge T$, which hold for small fixed $\eta$ and large $n$.

For $0\le t\le T/2$, group consecutive indices in fours, pairing indices two apart. Each pair contributes at least $d(t/T)=t/T$ by the triangle inequality. Thus $S_N\ge t$.

For $T/2\le t\le T$, set $L=\lfloor N/2\rfloor$, $y=x/T$, $v_j=t-jy$. The weights indexed by $2j,2j+1$ contribute
\[
 \tfrac12+d(v_j)-d(v_j-y/2)
 =\tfrac12+\tfrac12[d(v_j)-d(v_{j+1})]-J_j,
 \qquad J_j=d(v_j-y/2)-\tfrac12[d(v_j)+d(v_{j+1})].
\]
Here we used $d(v+1/2)=1/2-d(v)$. By convexity $J_j\le0$ unless the open interval from $v_{j+1}$ to $v_j$ contains a half-integer peak. There are at most $Ly+1$ such intervals, each costing at most $y/2$ by Lipschitz continuity. Telescoping and dropping any unpaired term gives
\[
 S_N\ge L/2-1/4-(Ly+1)y/2
 \ge N/4-3/4-x^2/T .
\]

Take $\delta=(1-\alpha)/64$ and $\eta=\delta/16$. For $\delta T\le x\le T/2$ the bound on $S_N$ alone suffices. Indeed $x^2/T\le x/2$ and $x/2-M/4$ dominates $T-n/4+3/4$ for large $n$. For $0\le x\le\delta T$, the deficit $x^2/T$ is at most $\delta x$. Adding the reserved weights and subtracting $t=T-x$ therefore gives at least
\[
 \beta\log M-(T-n/4)+(1-\alpha-2M/T-\delta)x
 -O_R((1+x)^{23/24}).
\]
The coefficient of $x$ exceeds $(1-\alpha)/2$, so the last two terms are bounded below by a constant independent of $n,x$. In the shorter quantile construction the rounding loss is already bounded. In either construction $\log M=\log n+O(1)$, so choosing $\beta>b/\log 2$ in the indicated range makes the displayed bound positive eventually. This proves the claimed obstruction on the full interval.
