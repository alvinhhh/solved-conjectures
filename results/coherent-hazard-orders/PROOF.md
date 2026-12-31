# A test for heterogeneous coherent systems

We address the heterogeneous questions at the ends of [Open Problems 1 and 2, §6 of Nafisah and Manshi](https://www.mdpi.com/2227-7390/15/1/55). We impose both marginal premises **on each matched pair of components**, allowing unrelated hazard shapes across components. We give an exact criterion even when admissibility restricts the curves that can be tested. For systems admitting every smooth positive input the answer simplifies to local derivative conditions.

## The comparison

Fix $n\ge1$ and $r>0$, $r\ne1$. For each system fix a nondecreasing Boolean working rule, zero on all failures and one on all successes, and a joint law of $n$ uniforms $U_i$ on $(0,1)$. Some components may be irrelevant. At exposure $x$ component $i$ works if $U_i\le e^{-x_i}$. Write $S(x)$ for the probability of system success and $K(x)=-\log S(x)$. These are survival coordinates. Reflecting the uniforms gives the corresponding failure copula. Denote the two cumulative-hazard functions by $A$ and $B$.

A marginal path $x$ starts at zero, its coordinates have positive smooth speeds $h_i=x_i'$ at positive ages, $x_i(t)=\int_0^t h_i$, and every $x_i$ tends to infinity. Require finite marginal power integrals on finite prefixes. On the first side require also that $A(x(t))$ is finite and absolutely continuous on every finite prefix and that its derivative $k(t)$ is positive almost everywhere with locally finite power integral including at zero. Make the corresponding requirements for $B(y(t))$ with derivative $\ell(t)$. We call these paths admissible. All statements work also if the marginal speeds must be smooth and positive through zero. System properness follows since success requires some component to work.

Changing a single threshold changes the success probability by at most the change in that marginal probability. Thus $S$ is Lipschitz and coordinatewise nonincreasing. Whenever a side admits any path, $S$ is positive at every finite nonnegative vector, since a proper path eventually dominates that vector. Hence $K$ is Lipschitz on compact boxes there. If a side admits no path, preservation is vacuous.

The question is whether the simultaneous premises

$$
x_i(t)\ge y_i(t),\qquad
\int_0^t h_i^r\ge\int_0^t (y_i')^r
\qquad(1\le i\le n,\ t>0)
\tag{1}
$$

imply $\int_0^t k^r\ge\int_0^t\ell^r$ at every age. The positive factor $1/r$ in the source cancels.

## The test

Call two admissible paths compatible at the start if (1) holds on some initial interval of positive length. With positive smooth initial speeds one can always speed up the first path initially by a sufficiently large constant, so every pair of shapes can be used.

**Theorem 1.** Universal preservation holds if and only if for each pair of admissible paths compatible at the start there are $n$ numbers $w_i\ge0$, fixed for the whole pair, with

$$
\sum_i w_i h_i(s)^r\le k(s)^r,\qquad
\ell(t)^r\le\sum_i w_i y_i'(t)^r
\tag{2}
$$

almost everywhere in the two **independent** parameters $s,t$. The theorem also holds if zero system hazards are permitted.

This replaces the search over synchronized schedules by a linear feasibility test on individual path velocities. The inequalities are invariant under separate smooth increasing changes of time with positive derivatives. Failure has a finite witness. Sufficiency follows by integrating (2) and using (1).

### Separation

Fix a pair compatible at the start. In $\mathbb R^{n+1}$ form the convex cone of finite nonnegative linear combinations of

$$
((h_i(s)^r)_i,-k(s)^r),\qquad
(-(y_i'(t)^r)_i,\ell(t)^r),
\tag{3}
$$

using positive Lebesgue points of the corresponding power functions and their precise values. If this cone misses the open positive orthant, convex separation gives a nonzero linear functional nonpositive on the cone and nonnegative on the orthant. Indeed both sets are cones and zero belongs to the first. All coefficients are nonnegative by continuity. The last coefficient must be positive, since otherwise every first-side generator would have strictly positive functional value. Normalize it to one and obtain (2) from the other coefficients.

If (2) fails, there is therefore a finite combination strictly positive in **all** coordinates. We show how to realize its signs by two smooth changes of time along the given paths.

### Realizing a finite witness

We keep both paths, changing only the rate at which each is traversed. A clock $\sigma$ replaces $x$ by $x\circ\sigma$. Each component speed and the system hazard are composed with $\sigma$ and multiplied by $\sigma'$. For a smooth clock with strictly positive speed, unchanged near zero and tending to infinity, this preserves admissibility. In particular it preserves strict positivity almost everywhere even for a singular copula.

**Making room at the start.** Keep the original clocks until a positive age $a$ in the initial interval, before all selected parameter values. Keep the first clock unchanged a little longer. On $[a,a+d]$ reduce the second clock speed smoothly from one to $1/2$, nonincreasingly, constant near both ends. Write $\tau$ for this clock and $v=\tau'$. On a fixed small neighborhood to the right of $a$ all the $\log y_i'$ have a common Lipschitz bound $M$. Since $0\le t-\tau(t)\le d(1-v(t))$,

$$
\log\frac{v(t)y_i'(\tau(t))}{y_i'(t)}
\le -(1-Md)(1-v(t)).
$$

Choose $Md<1$ and keep the whole interval inside the original ordered portion and before the selected values. The second speeds have only decreased relative to the original ones, strictly on an interval. Thus all $2n$ marginal gaps are strictly positive at the end. The system difference so far is finite.

**Concentrating power.** First allow clocks to pause. Merge repeat samples on each path. Replace the samples by small disjoint intervals of path parameter in their natural order, so the corresponding averages of (3), with the original coefficients, still sum to a strictly positive vector. This is possible by Lebesgue differentiation. A constant clock speed $v>0$ on a parameter interval of length $d$ contributes the average vector times $dv^{r-1}$, by substitution. For any prescribed coefficient $b>0$ take $v=(b/d)^{1/(r-1)}$.

Let the first path travel alone past all its samples to an endpoint strictly above the entire planned second path in every coordinate. This is possible by properness of every component. Then let the second travel alone past its own samples. Let both advance a positive distance, even if one list is empty. Use fixed unit clock speeds between sample intervals. On the samples realize the coefficients multiplied by a common large number. Contributions between samples and on the initial piece are fixed. Thus at the end the marginal power gaps are strictly positive and the system power gap is strictly negative. The cumulative gaps are strictly positive by the endpoints. During this block each marginal gap first increases and then decreases. It is bounded below by the smaller of its two strictly positive endpoint values.

**Removing pauses.** On this finite block approximate each piecewise constant clock speed by smooth strictly positive speeds, bounded uniformly, equal to the incoming constant near the start and to one near the end, with exactly the original displacement. Indeed, lift zeros by a vanishing amount and interpolate over shrinking intervals by smooth cutoffs flat at each end. Correct the resulting vanishing integral error with a fixed smooth bump of integral one inside a positive constant segment. For small errors the speeds there remain positive.

Clock values converge uniformly, hence so do all marginal exposures and all marginal prefix power integrals, the latter by dominated convergence of the speeds' powers in $L^1$. The same conclusion for the **terminal** system integrals follows even with merely measurable path hazards. They are essentially bounded on this compact positive parameter range by local Lipschitz continuity. On an old pause the new contribution vanishes by that bound and convergence of the clock speed to zero almost everywhere. On an old moving interval the clock speeds are bounded away from zero outside the shrinking transition strips. The strips have vanishing cost by the uniform upper bounds. Off the strips change variable back to path parameter. The integrand is the fixed path hazard to power $r$, multiplied by the new clock speed at the inverse parameter to power $r-1$. That multiplier converges to the old constant power at interior levels and stays bounded. The endpoints converge, so dominated convergence applies with zero extension. All required strict signs survive.

**Continuing forever.** At the end of the smooth block both clocks have speed one. Repeat the following construction. Plan a further advance by one unit of second parameter at unit speed. First let the first path advance by at least one parameter unit to dominate that second endpoint strictly in every coordinate. Choose its constant clock speed to make its power gains exceed all corresponding second gains. Indeed the finitely many strictly positive first-side parameter integrals are all multiplied by the same $v^{r-1}$, which can be arbitrarily large. Execute the second advance with the first clock paused, having paused the second during the first advance. As before the minimum marginal gaps are positive, so remove pauses with the same endpoints, duration and unit speeds near the joins. Every block lasts at least one unit of time, and both clocks diverge. This gives globally smooth positive marginal speeds at positive times and preserves the earlier violation. Necessity is proved.

## Explicit classification when all inputs are admissible

Suppose each system admits every smooth positive marginal path with finite marginal power integrals. For example, it suffices that survival is positive at finite points and each cumulative function is continuously differentiable in the interior with nonzero gradient there. With the convention allowing zero output hazards, positive survival at finite points alone suffices. Indeed on each compact box the output speed is bounded almost everywhere by a constant times the sum of marginal speeds. The sum has locally integrable $r$th power for finite $n$.

Call a component relevant if changing its state can change the Boolean rule's output. Let $I$ be the relevant set for the second rule. When $r>1$ write $r'=r/(r-1)$.

**Theorem 2.** Universal preservation is equivalent to the following conditions. Derivative bounds refer to almost every point of the open positive orthant.

- For $r>1$, require $\partial_i A\ge1$ for each $i\in I$ and $\|\nabla B\|_{r'}\le1$.
- For $0<r<1$, require $I=\{i\}$ and $\partial_i A\ge1$ for this $i$.

In particular a **common** structure and copula preserve the order precisely for a projection, meaning that system success is exactly the success of one fixed component. For different copulas with the same rule, every relevant component must be required for success, so only a series rule on the relevant components can possibly work.

### Comparing finitely many velocities

Choose a finite list of interior differentiability points $p_j$ of $A$ strictly increasing in every coordinate, and separately such a list $q_l$ for $B$. Give them nonnegative velocities $u_j,v_l$, respectively. Under universal preservation we have

$$
\left(\forall i,\quad \sum_j u_{ji}^r\ge\sum_l v_{li}^r\right)
\quad\Longrightarrow\quad
\sum_j(\nabla A(p_j)\cdot u_j)^r
\ge\sum_l(\nabla B(q_l)\cdot v_l)^r .
\tag{4}
$$

For strictly positive velocities pass smooth paths through the points with exactly those velocities and common initial velocities. To construct each coordinate, prescribe the positive speeds on small neighborhoods of the chosen times and at the start. Join with smooth cutoffs to a small positive constant elsewhere. Make the prescribed neighborhoods and the constant small enough that each required displacement exceeds the integral so far on its interval. A positive multiple of a smooth bump inside each intervening gap supplies the difference. End with constant positive speeds. The two paths can agree on an initial interval.

Use (2) with these paths. At a chosen point the output derivative exists by the chain rule. Taking $r$th roots in (2) bounds that derivative on the appropriate side almost everywhere nearby by a **continuous** function of the input speeds. Integrating over shrinking intervals gives the same bound at the selected point. Raise back to power $r$, sum and use the component inequalities. For nonnegative velocities with both lists nonempty, add $\epsilon$ to all first velocities, then a sufficiently small positive amount to all second velocities to preserve the now strict component inequalities. Pass to the limit. The empty cases are immediate.

Here are two consequences of the Lipschitz property used below. First, $0\le\partial_i K(x)\le e^{-x_i}/S(x)$ wherever the derivative exists. In particular the upper bound tends to one at the origin. Second, an almost-everywhere bound on a partial derivative integrates on **every** interior coordinate segment. An almost-everywhere upper bound on a gradient norm similarly bounds directional increments by the dual norm of the displacement. To see both, convolve locally with nonnegative smooth kernels of integral one. The weak derivatives of a locally Lipschitz function are its almost-everywhere derivatives. The bounds persist by averaging, so integrate for the smooth functions and pass to the locally uniform limit. We also use that these functions are differentiable almost everywhere by Rademacher's theorem.

### Relevant components

Fix $i\in I$. Choose one configuration of the other components in which $i$ decides success. Let those other thresholds tend to the deterministic configuration by taking exposures to zero or infinity. The probability of any error in the configuration is at most the sum of the individual error probabilities. Thus $B$ on those sections tends to $x_i$ for every fixed finite $x_i>0$. An upper bound $\partial_i B\le c<1$ almost everywhere would contradict this limit by integrating between two distinct positive values of $x_i$. Consequently the essential supremum of $\partial_i B$ is at least one. Use one velocity $e_i$ on each side of (4) to deduce $\partial_i A\ge1$ almost everywhere.

This makes $i$ indispensable to the first rule. Indeed by integrating and taking the other exposures to zero we get $A(te_i)\ge t$ for $t>0$. If the first rule could work without $i$, all other components working would suffice, making $A(te_i)=0$.

### The case above one

Test an arbitrary $v\ge0$ at one point $q$ on the second side. Use the separate velocities $v_i e_i$ at strictly ordered differentiability points of the first side approaching zero. Such points exist in successively ordered small open boxes. The upper bounds near zero in (4) give

$$
(\nabla B(q)\cdot v)^r\le\sum_i v_i^r.
$$

By duality and nonnegativity of the derivatives this is $\|\nabla B(q)\|_{r'}\le1$.

Conversely the asserted derivative bounds give $k\ge\sum_{i\in I}h_i$ and $\ell\le(\sum_{i\in I}(y_i')^r)^{1/r}$ almost everywhere. Indeed the first inequality follows by integration along coordinate segments and monotonicity in the remaining coordinates. For the second use the increment bound for the gradient norm, ignoring irrelevant coordinates. Divide the increments by elapsed time and differentiate on the paths. Now $k^r\ge\sum_{i\in I} h_i^r$, so the component power premises imply the required order.

### The case below one

A singleton $I=\{i\}$ makes $B(y)=y_i$, and the first derivative bound suffices. Suppose $I$ has at least two elements. A minimal working set is an inclusion-minimal set whose members working ensure success. We claim there are distinct $i,j$, a minimal working set $P$ containing $i$, and a differentiability point $y$ of $B$ where $d=\partial_j B(y)>0$ and all of $P$ work together with positive probability.

If some minimal working set $P$ has at least two elements, choose $i,j$ in it. Take small positive exposures in $P$ and large finite exposures elsewhere. The union bound ensures positive probability of all of $P$ working. Holding two distinct small test values for $y_j$ fixed, the difference of the corresponding $B$ values tends to the difference of those test values as all other members of $P$ become certain to work and outsiders certain to fail. By continuity the difference is positive on an open set of other exposures. Integrate on the $j$-lines and use Fubini to get a differentiability point as claimed. If all minimal working sets are singletons, choose two relevant components. Each is a singleton working set, by relevance, and $\partial_j B>0$ on a set of positive measure by the previous supremum argument. Take $P=\{i\}$.

On the open orthant strictly above $y$ the essential supremum of $\partial_i B$ is at least one. To see this increase the exposures in $P$ slightly, keeping a positive probability of joint success there, and set every outside exposure to $M$ large. At this starting point $B$ is bounded independently of $M$. Increase the $i$th exposure to $M$ as well. Now $P\setminus\{i\}$ cannot work alone, so success probability is at most $ne^{-M}$. The increment of $B$ is at least $M-O(1)$, proving the lower bound on the supremum by integration.

Use second-side velocities $a e_j$ at $y$ and $e_i$ at a differentiability point strictly above $y$ with $\partial_i B>1-\eta$. Use a single first-side velocity $e_i+a e_j$ near zero. Let the first point approach zero and $\eta\downarrow0$. By (4),

$$
(1+a)^r\ge 1+d^r a^r\qquad(a>0).
$$

This is impossible because $(1+a)^r-1\le ra$ and $a^{r-1}\to\infty$ as $a\downarrow0$.

This proves Theorem 2. For a common functional and $r>1$, two relevant coordinates with derivatives at least one would already contradict the norm bound. This gives the projection conclusion in both ranges.

## What can be read from a diagonal?

For a specified exposure vector it suffices to know the expectation of the Boolean rule there. Expanding that rule as a multilinear polynomial uses only the joint survival probabilities of the subsets with nonzero coefficients. Conversely any interior vector is realized at age one by constant component hazards. Hence in the all-input class two functionals give identical output laws for all inputs exactly when they agree throughout the interior. For a parallel maximum the failure distribution is the full failure copula at the vector of failure probabilities, so all its interior values matter for this identification.

The order question can require less information. For example a common rule with two relevant components that is not series on its relevant components fails universal preservation for any two copulas in the all-input class. Nevertheless even deciding **whether preservation holds** can require off-diagonal data.

Fix $r>1$ and take two-component series rules. On the second side set

$$
B(x,y)=(x^r+y^r)^{1/r}.
$$

In survival coordinates $u=e^{-x},v=e^{-y}$ the joint survival function $e^{-B}$ is a copula. It has uniform margins and extends continuously with zero values on the lower edges. Its interior mixed derivative in $u,v$ is $e^{-B}(B_x B_y-B_{xy})/(uv)>0$, since $B_{xy}<0$. Hence rectangle increments are nonnegative, including at boundary points by continuity. Its gradient in exposure coordinates satisfies $\|\nabla B\|_{r'}=1$.

Independent first components have $A(x,y)=x+y$, so preservation holds. Instead use first-side survival copula

$$
S_*(u,v)=uv[1+\epsilon(1-u)(1-v)(u-v)],\qquad \epsilon=1/64 .
$$

The boundary values are unchanged. The mixed derivative of the perturbation before multiplying by $\epsilon$ is $2u-2v-3u^2+3v^2+6u^2v-6uv^2$, of absolute value at most $22$ on the unit square. Thus the density is strictly positive. Both series systems in this example allow all the stipulated inputs. In particular, positive copula density gives strictly positive interior partial derivatives of the perturbed cumulative hazard.

The survival diagonal remains $u^2$, and the corresponding failure diagonal also remains unchanged by reflection. Yet where $u=v\in(0,1)$ the perturbed first cumulative hazard satisfies

$$
\partial_y A=\frac{v\,\partial_v S_*}{S_*}=1-\epsilon v(1-v)^2<1 .
$$

The strict inequality persists on an open set by continuity. Theorem 2 now rules out preservation. Thus even the two pairs of diagonals together cannot in general decide the comparison.

At $r=1$, in the all-input class the criterion reduces to $A(x)\ge B(x)$ for every positive $x$, by equal constant inputs for necessity and monotonicity for sufficiency. At the nonunit indices the conditions of Theorem 2 also give this usual stochastic comparison, by integrating the derivative bounds from zero.
