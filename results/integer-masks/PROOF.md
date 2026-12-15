# Optimal additive integer masks for every finite prior

[Pääkkönen, §VII](https://arxiv.org/pdf/2611.16066v3) · [Exact examples](verify.py)

Let a secret have positive probabilities $p_x$ on a finite set $S\subset\mathbb Z$ of at least two points. An independent integer mask of law $q$ is added. For one guess after observing the sum, the cost, success probability and optimal value are
$$
 C(q)=\sum_j|j|q_j,\qquad V(q)=\sum_y\max_{x\in S}p_xq_{y-x},\qquad
 F(c)=\inf_{C(q)\le c} V(q).
$$
We use $c\ge0$. The success formula is Proposition 1 of the source. Write $P=\max p_x$ and $c_*=\inf\{C(q):V(q)=P\}$, with empty infimum infinite. All logs below are natural.

**Theorem.** The following finite procedures determine $c_*$, $F(c)$ and an optimal law. For rational inputs all comparisons and polyhedra can use rational arithmetic. For real inputs allow exact comparisons. In particular, the frontier is polygonal with finitely many pieces on each compact subinterval of $[0,c_*)$. There are infinitely many pieces, accumulating only at $c_*$ (possibly infinity).

* If there is just one mode, $c_*$ is finite and attained. We give a finite formula for it and a mask with ultimately geometric tails along progressions. As $\delta\downarrow0$,
$$F(c_*-\delta)-P=\Theta_p\!\left(\frac{\delta}{\log(1/\delta)}\right).$$
* If the extreme modes are distance $d>0$ apart, $c_*=\infty$ and
$$\lim_{c\to\infty}c(F(c)-P)=Pd/4.$$

The construction allows gaps in the support and any order of the probabilities. No finite truncation error is needed. It gives finite linear programs, with no efficiency claim. For a one-point secret the answer is identically one.

## 1. Exact localization below the threshold

On nonnegative summable sequences the same expression $V$ is monotone, subadditive, positively homogeneous and at most the total mass. Hence $V$ is convex and $1$-Lipschitz in $\ell^1$. It is at least $P$ on probability laws, by sticking to a mode. Uniform masks on $[-l,l]$ have value tending to $P$, since at most $2l+1+\max S-\min S$ output sites contribute, each at most $P/(2l+1)$.

Every finite budget admits an optimizer. The bound on cost gives tightness by the tail bound $c/(m+1)$ outside $[-m,m]$. Extract a coordinatewise convergent subsequence from a minimizing sequence. The limit has mass one by tightness and cost at most $c$ by finite partial sums. The convergence is in $\ell^1$ by the same tail bound. This is the compactness argument used for a bit in the source. Mixing laws gives convexity of $F$. Uniform masks and convexity show strict decrease wherever $F>P$.

Fix $B<c_*$. Compute lower bounds $L_m$ by minimizing $V(u)$ on nonnegative vectors supported on $[-m,m]$ with
$$1-B/(m+1)\le \sum u_j\le1,\qquad C(u)\le B.$$
This is a finite LP. For each possible output $y$ introduce a variable above every $p_xu_{y-x}$, with off-window entries zero, and minimize their sum. Restricting any feasible mask to the window gives $L_m\le F(B)$. Conversely adding its missing mass at zero to an LP minimizer gives
$$ F(B)\le L_m+B/(m+1). $$
So the search for $L_m>P$ terminates. Find a uniform mask $v$ on $[-l,l]$ with $V(v)<L_m$, and put $G=L_m-V(v)>0$. Choose an integer $N\ge l$ with
$$(N+1)G>C(v).$$

**Every optimal law for every $0\le c\le B$ is supported on $[-N,N]$.** In fact take any feasible $q$ having mass $a>0$ outside. Move all that mass to zero, obtaining $w$. Then $V(w)\le V(q)+a$ and $C(w)\le C(q)-(N+1)a$. Choose $0<g<G$ still satisfying $(N+1)g\ge C(v)$. The law
$$q'=\frac{g w+a v}{g+a}$$
has cost at most $C(q)$ and strictly smaller value, since $V(q)\ge L_m>V(v)+g$. It already lies inside the window.

Thus solve the mass-one LP on this last window with cost at most $c$. This computes all optimizers and, parametrically, every affine piece up to $B$. Indeed the attainable upper bounds on cost and value form a polyhedral projection. One can also cap both coordinates on a compact rectangle and take the lower boundary of the convex hull of projected vertices. The strict margin in the choice of $N$ gives strict improvement in value whenever mass lies outside the window.

## 2. Computing the critical budget

Translate a mode of the secret to zero. This translates the observation and does not change the mask cost. Set $r_x=p_x/P$, so $r_0=1$. Equality $V(q)=P$ holds exactly when
$$q_j\ge r_x q_{j-x}\quad(j\in\mathbb Z,\ x\in S). \tag{1}$$
Indeed these are the termwise conditions for equality with the zero-mode contribution. Another mode would force positive mass to persist forever along a nonzero step. Thus tied modes give infinite critical budget.

Suppose henceforth the mode is unique. Put $D=\max_{x\in S}|x|$, $r=\max_{x\ne0}r_x$ and $\rho=1-(1-r)/D<1$. Then $\rho^D\ge r$. For any integer $u$ let $K(u)$ be the maximum product of the step weights $r_x$ over paths summing to $u$, with steps in $S\setminus\{0\}$. Include the empty path, and set the value to zero if unreachable. We have
$$K(0)=1,\qquad K(u)\le\rho^{|u|},\qquad K(u+v)\ge K(u)K(v).$$
For a finite computation discard zero-sum submultisets, which only improves a product. In a reduced multiset a positive and a negative step cannot both occur at least $D$ times, as suitable multiples cancel. Hence one sign has fewer than $D$ copies of each of at most $D$ steps. Its total absolute displacement is at most $D^3$, so the total number of steps is at most $|u|+2D^3$. This proves attainment whenever reachable and gives a finite enumeration.

The normalized kernel satisfies (1) and costs at most $2\rho/(1-\rho)^2$. Choose $R$ an integer at least this bound. On the core $[-R,R]$ take nonnegative seeds $b_i$ of total one and extend by
$$ E_b(j)=\max_{|i|\le R} b_i K(j-i). $$
This satisfies (1). It is the least extension dominating the seeds by iteration of (1). Require $E_b(i)=b_i$ on the core, just finitely many linear inequalities. Then
$$ c_*=\min_b\frac{\sum_j |j| E_b(j)}{\sum_j E_b(j)}. \tag{2}$$
To see sufficiency, normalize the extension. For necessity take any law satisfying (1) with cost at most $R$, restrict to the core and extend. The core mass is positive. This leaves the core unchanged and only removes mass at distances greater than $R$. Renormalizing cannot increase the mean cost. Scaling the original seeds to total one has no effect on the ratio. In particular the admissible seed set is nonempty.

**Finite evaluation of (2).** If there are no positive steps the right tail vanishes. Otherwise choose a positive step $a$ maximizing $\alpha=r_a^{1/a}$ over positive steps. For all steps, including negative ones, $r_x\le\alpha^x$. At displacement $u\ge D^2$, group the steps other than $a$. As long as there are at least $a$ of them, remove a nonempty subsequence of sum divisible by $a$, found by comparing prefix residues. After all removals, the fewer than $a$ remaining exceptional steps have total $e$ with $|e|\le (a-1)D$. Complete them with $(u-e)/a$ copies of $a$. This is a nonnegative integer. The new product dominates the old one by the bound $\alpha^x$ on every discarded factor. Conversely each such choice is allowed. The candidate exceptional lists depend only on $u\bmod a$, so
$$ K(u+a)=r_a K(u)\qquad(u\ge D^2),$$
also for unreachable residues. The same recurrence holds for $E_b$ starting at $R+D^2$. Reflection gives the other tail.

Consequently only finitely many values of $E_b$ are needed. On each progression starting at absolute distance $j$ with first value $w$, step $a$ and ratio $t$, its mass and moment are
$$ w/(1-t),\qquad w\left(j/(1-t)+a t/(1-t)^2\right).$$
Enumerate which seed attains each of the finitely many maxima needed. On every resulting closed polytope (2) is a ratio of linear forms with positive denominator. Its minimum occurs at a vertex, since the ratio at a convex combination is a weighted average of vertex ratios. This proves (2), including attainment and the rational claim. Compare roots by clearing integer powers. For $c\ge c_*$ use the same minimizing extension.

## 3. The end of the frontier

**Unique mode.** Write $c=c_*-\delta$, take any feasible $q$, and let
$$ e_j=\max_x r_x q_{j-x}-q_j,\qquad \sum_j e_j=(V(q)-P)/P. $$
Extend the unscaled core $q|_{[-R,R]}$ by the preceding maximum, calling the result $w$. Its positive mass need not be one. We have $w_j\ge q_j$ on the core and $w_j\le\rho^{|j|-R}$ outside. Also
$$ (w_j-q_j)_+\le\sum_i K(j-i)e_i. \tag{3}$$
Indeed choose a maximizing path to $j$ from a core seed when $w_j>0$. It has no repeated vertex. Iterate $q_v\ge r_xq_{v-x}-e_v$ along it. Each error has coefficient the product on the remaining suffix, bounded by $K(j-v)$.

Since $w$ normalizes to a law satisfying (1), $\sum (|j|-c_*)w_j\ge0$. Subtracting the corresponding expression for $q$ yields, for any integer $M\ge R$,
$$
 \delta\le \sum_j (|j|-c_*)(w_j-q_j)
 \le M\|K\|_1\sum_j e_j+2\sum_{j>M} j\rho^{j-R}.
$$
Negative coefficients occur only on the core, where the difference is nonnegative. Choose $M=O_p(\log(1/\delta))$ making the tail at most $\delta/2$ by geometric summation. This gives the lower bound.

For the reverse bound take a minimizing law in (2). For some fixed $i$ of positive mass and a nonzero step $a$, its mass at $i+ma$ is at least $q_i r_a^m$ by (1). Take $m=\lfloor\log(1/\delta)/(2\log(1/r_a))\rfloor$. For small $\delta$, this mass is at least $q_i\sqrt\delta$, and the distance $l=|i+ma|$ is of order $\log(1/\delta)$. Moving mass $\delta/l$ from that point to zero saves exactly $\delta$ in cost and increases vulnerability by at most $\delta/l$.

**Tied modes.** Translate the leftmost mode to zero and let the rightmost be $d$. Set $A=\sum_{i=0}^{d-1}\max_{j\equiv i\bmod d}q_j$. Each maximum exists by summability. Summing positive increases along the progressions, or decreases in the opposite direction, gives
$$V(q)-P\ge P\sum_j(q_{j-d}-q_j)_+\ge PA.$$
An interval $[-t,t]$ contains at most $1+2t/d$ sites in each residue. Integration of the tail probability gives
$$ c\ge\int_0^\infty(1-A-2At/d)_+\,dt=\frac{d(1-A)^2}{4A}.$$
In particular $A\ge d/(4c+2d)$.

For the upper bound put $D=\max|x|$ and choose a fixed $0<\beta<1$ with $\beta^D\ge r_x$ for every nonmodal symbol. Take the unnormalized mask $w_j=\beta^{\operatorname{dist}(j,[-l,l])}$ with integer $l\ge d$. Its mass is $Z=2l+O_p(1)$ and its normalized cost is $l/2+O_p(1)$ by geometric summation. Every nonmodal term $r_xw_{j-x}$ is at most $w_j$. Among modes only the two extremes are needed, since their flat intervals overlap and cover those of all intermediate shifts. The maximum of the two translates has a plateau longer by $d$ with the same two tails. Therefore the normalized value is $P(1+d/Z)$. Take $l=\lfloor2c-K_0\rfloor$ with a sufficiently large fixed $K_0$ so the law is feasible. This proves the limit.

Strict decrease and the unique-mode sublinear excess rule out a last affine segment at a finite threshold. For an infinite threshold a strictly decreasing affine ray could not stay bounded below. Together with §1 this proves the piece count.

## 4. Uniqueness for a biased bit

There is also a direct equality-case answer to the first question in §VII. This part follows from the source's own Lemma A, Lemmas 15–17 and Theorem 13. We retain its symbols $T_{L,k},C_k,V_k$ for the normalized geometric block, its cheapest cost over shifts and its value.

For $c<c_*$ draw any supporting line to the polygonal frontier at $c$ with slope $-\sigma<0$. Lemma A decomposes any mask into geometric blocks, preserving cost and value **exactly on average**. Each block satisfies
$$V_k+\sigma C(T_{L,k})\ge V_k+\sigma C_k\ge F(c)+\sigma c.$$
For an optimizer, integration forces equality almost surely and full spending. Thus all blocks must use a cheapest shift and lie on the selected face. Conversely any mixture of those blocks with mean cost $c$ is optimal by convexity and the lower bound.

In an open segment with no collinear extra vertex or shift tie only the two endpoints with their respective cheapest shifts are possible. Their weights are uniquely fixed. At a strict vertex use an interior supporting slope, so only that vertex occurs. For ties the face description above gives all solutions, including the additional collinear points of Lemma 16. At $c=c_*$ the analogous statement uses the cheapest infinite blocks by the zero-advantage decomposition in the source. This consequence is separate from the finite-prior construction.
