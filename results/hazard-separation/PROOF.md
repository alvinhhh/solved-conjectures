# A separation theorem for power-mean hazard orders

The scalar conjecture in [Nafisah and Manshi, §6, Open Problem 1](https://www.mdpi.com/2227-7390/15/1/55) is true on every nonempty admissible class in the sense specified below. We prove the more general two-factor criterion of Open Problem 2 for identical-marginal maxima, including merely measurable factors as in Open Problem 4. The proof does not require monotonicity, bounded variation or a limit of either factor at zero.

## Setting and statement

Fix $0<r\ne1$. A smooth positive hazard $h$ on $(0,\infty)$ defines a proper lifetime when $H(t)=\int_0^t h$ is finite for finite $t$ and $H(\infty)=\infty$. Write $P(t)=\int_0^t h^r$. The two marginal hypotheses are

$$
H_X(t)\ge H_Y(t),\qquad P_X(t)\ge P_Y(t)\qquad(t>0).
$$

The second is exactly the paper's $\mathrm{FRA}(r)$ comparison, since its positive factor $1/r$ cancels. We use two cumulative-hazard distortions

$$
K_i(z)=\int_0^z a_i(u)\,du,\qquad i=X,Y,
$$

finite on compact intervals, unbounded at infinity, with positive finite measurable factors almost everywhere. In terms of a distribution-function distortion $D_i$ this means $K_i(z)=-\log(1-D_i(1-e^{-z}))$. The regular case (R) of the paper has continuous positive factors on the open half-line.

The transformed cumulative hazard is $K_i(H_i(t))$. Its derivative almost everywhere is $a_i(H_i(t))h_i(t)$, by ordinary change of variable. The transformed power integral is

$$
W_i(t)=\int_0^t B_i(H_i(s))h_i(s)^r\,ds,
\qquad B_i=a_i^r .
$$

Admissibility means all the indicated integrals are finite on every compact time interval, including at zero. Assume that each side admits at least one such smooth positive hazard. The two hazards need not initially be the same. The precise origin issue is addressed below.

**Theorem.** For all admissible pairs, the two marginal hypotheses imply $W_X(t)\ge W_Y(t)$ for every $t>0$ if and only if

$$
\operatorname*{ess\,inf}_{z>0} a_X(z)
\ \ge\
\operatorname*{ess\,sup}_{z>0} a_Y(z).
\tag{1}
$$

Under (1) the transformed usual stochastic comparison holds as well. If (1) fails, one can violate the power comparison with smooth positive hazards agreeing near zero and ultimately equal to one.

For sufficiency take a constant $c$ between the essential bounds. Null sets of levels pull back to null sets of positive times since each $H_i$ has a smooth local inverse there. Thus $W_X\ge c^rP_X\ge c^rP_Y\ge W_Y$. Similarly $K_X(H_X)\ge cH_X\ge cH_Y\ge K_Y(H_Y)$.

## A common start

On any compact interval of strictly positive levels the speed $h_i(H_i^{-1}(z))$ of an admissible path is bounded above and bounded away from zero. The substitution

$$
W_i(t)=\int_0^{H_i(t)} B_i(z)
     h_i(H_i^{-1}(z))^{r-1}\,dz
\tag{2}
$$

therefore implies $B_i\in L^1_{\rm loc}(0,\infty)$.

There is a common admissible start up to any chosen positive level. When $r<1$ take speed one since $a_i^r\le 1+a_i$. For $r>1$, take one admissible path on each side and let $q_i(z)$ be the derivative of its inverse time $H_i^{-1}(z)$. It is smooth and positive for $z>0$. All three integrals of $q_i,q_i^{1-r},B_iq_i^{1-r}$ are finite from zero to any finite level, by elapsed time, marginal power and (2). Use $q=q_X+q_Y$ as the common inverse time derivative and invert $t(z)=\int_0^z q$. Since $1-r<0$, both power integrals for either side remain finite. Keep this common smooth segment available a little past the chosen level.

For the continuous factors in (R), existence is automatic with smoothness on positive times. In the case $r>1$ choose a positive smooth $q$ between $b=1+a_X+a_Y$ and $2b$ on the open half-line. For example, cover by neighborhoods on which $\sup b<2\inf b$, refine locally finitely and average the corresponding local upper bounds with a smooth partition of unity. Then $q$ is integrable through zero, $q\ge1$ and $B_iq^{1-r}\le a_i$. Its inverse construction is proper since $\int_0^\infty q=\infty$.

If smoothness and strict positivity are required **also at time zero**, existence on side $i$ is equivalent to $\int_0^M B_i<\infty$ for every finite $M>0$. This follows from (2) and the bounds on speed near zero, and then a common unit start works. If either side admits no path, the universal comparison is vacuous. This qualification matters for arbitrary scalar distortions. For example $K(z)=z^{1-1/r}$ when $r>1$ satisfies (R) but $B$ is a positive multiple of $1/z$. For copula diagonals $a$ is bounded near zero by Lipschitz continuity of the diagonal and the denominator $1-D(1-e^{-z})$ tending to one.

## Testing independent levels

Suppose (1) fails. Since the power is strictly increasing, there are Lebesgue points of $B_X,B_Y$ with the first value strictly less than the second. By differentiation choose nondegenerate compact intervals $I_i=[l_i,u_i]$ in $(0,\infty)$ with averages

$$
b_X=\frac{1}{|I_X|}\int_{I_X} B_X
<\frac{1}{|I_Y|}\int_{I_Y} B_Y=b_Y.
$$

No relative ordering or disjointness is needed. Choose a Lebesgue point $z_0$ of $B_Y$ strictly between zero and both left endpoints, and a Lebesgue point $L$ of $B_X$ strictly above both right endpoints. Follow the common start to $z_0$. Let $C$ be the transformed power difference $W_X-W_Y$ so far. Choose $E_X>E_Y>0$ with

$$
E_X-E_Y>1,\qquad C+b_X E_X-b_Y E_Y<-1.
$$

For instance take $E_X=E_Y+2$ and then $E_Y$ sufficiently large. This absorbs any finite initial discrepancy.

A constant speed $v>0$ traverses an interval $I$ of levels in time $|I|/v$. The marginal power cost is $|I|v^{r-1}$, and the transformed cost is $v^{r-1}\int_I B_i$. Thus on $I_i$ take $v=(E_i/|I_i|)^{1/(r-1)}$. On any other fixed compact interval both costs can be made arbitrarily small simultaneously, by a small positive speed for $r>1$ and a large finite speed for $0<r<1$.

Plan two consecutive phases of finite duration, provisionally ignoring the inactive side.

1. $X$ moves from $z_0$ to $L$, spending $E_X$ on $I_X$.
2. $Y$ moves from $z_0$ to $u_Y$, spending $E_Y$ on $I_Y$.

Choose the other speeds so the sum of all off-interval marginal and transformed costs is less than $1/4$. Fix the durations. At their common final time $T$ the planned cumulative difference is $L-u_Y>0$, the marginal power difference is positive and the transformed power difference is negative.

Now give the inactive side speed $\eta>0$, smaller than every active speed. Keep the moving speeds and durations unchanged. During the second phase this translates the moving intervals of $Y$ by $\eta$ times the first phase duration. Their transformed costs converge to the planned ones by absolute continuity of the integral on compact interior intervals. An idle period of length $d$ starting at the relevant Lebesgue point $z=z_0$ or $L$ costs $\eta^r d$ in marginal power and

$$
\eta^{r-1}\int_z^{z+\eta d} B_i(u)\,du
=\eta^r d\,(B_i(z)+o(1))
$$

in transformed power. Both vanish as $\eta\downarrow0$. Thus all three strict signs at $T$ hold for some fixed positive $\eta$.

During the first phase $h_X>h_Y$, during the second $h_X<h_Y$. The two marginal differences first increase and then decrease, because the power is increasing. They start at zero and finish positive. This proves both inequalities on **every** prefix. Continue with a common unit tail so both differences stay constant.

## Smoothing without a continuity assumption on the factors

Keep $\eta$ fixed. Blend the two vector values at each jump by the same smooth nondecreasing cutoff, flat at both ends, in disjoint time intervals of length tending to zero. At the first jump use the smooth continuation of the common start on the left of the blend. At the last jump use an interval ending at $T$, so that the unit tail starts exactly at $T$. Only the switch between the two phases can change the sign of $h_X-h_Y$, and its blend changes it once. All speeds stay strictly positive. It remains to verify that the three strict endpoint signs persist.

The smoothed speeds agree with the originals outside the blends. On the part from the end of the unchanged common start to $T$ they have fixed positive lower and finite upper bounds. Thus cumulative hazards converge uniformly, and marginal power integrals converge. The inverse times converge at each level strictly inside the limiting range, by uniform convergence and the speed lower bound. Except at finitely many levels corresponding to the old jumps, the speed at the inverse time converges to the old speed, since eventually it is in the same constant segment. In (2), keep the unchanged starting integral separate and extend the rest by zero outside each moving range. These ranges lie in a fixed compact subset of $(0,\infty)$, and the integrands there are bounded by a constant times $B_i$, an integrable function. Dominated convergence proves convergence of the transformed integrals even at discontinuous factors.

All strict signs at $T$ now persist. The single switch gives the marginal comparisons at all earlier times and the common tail gives them at all later times. The new hazards are smooth, proper and admissible by (2), local integrability at positive levels and the unchanged start. This proves necessity.

## Consequences

**One distortion.** With $a_X=a_Y$, (1) forces a positive constant almost everywhere. Absolute continuity gives $K(z)=cz$, hence $D(u)=1-(1-u)^c$, including the endpoints. Conversely this multiplies each power integral by $c^r$. In (R) the factor equality holds everywhere in the interior.

**Two ordinary copula diagonals for parallel maxima.** The Fréchet bounds for a diagonal of dimension $n_i$ give

$$
z-\log n_i\le K_i(z)\le z .
$$

In particular $K_i(z)/z\to1$ at infinity. Since $a_X\ge c\ge a_Y$ almost everywhere, averaging gives $1\ge c\ge1$. Now $K_X(z)\ge z$ forces equality everywhere. The exact criterion becomes

$$
D_X(u)=u,\qquad a_Y(z)\le 1\ \text{almost everywhere}.
$$

The second diagonal need not be the identity. For instance $D_Y(u)=u^n$ has factor $nu^{n-1}/(1+u+\cdots+u^{n-1})\le1$ at $u=1-e^{-z}$. With the same diagonal on both sides, only the identity works, also for merely measurable positive factors arising from absolutely continuous $K$.

**The unit index.** For $r=1$, $P=H$ and $W=K(H)$. The criterion is simply $K_X(z)\ge K_Y(z)$ at every level, by comparison at equal unit hazards for necessity and monotonicity for sufficiency. This explains the exclusion of $1$ from the separation theorem.
