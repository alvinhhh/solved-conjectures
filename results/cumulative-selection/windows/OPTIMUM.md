# Optimal allocation after the comparison weight reaches one

The [87/40 proof](PROOF.md) uses thirteen stopping times. There is an exact continuous solution to this part of the comparison problem. The finite table is convenient because it replaces the inverse function in the optimal rule by a few rational numbers. This result concerns the comparison method with its initial weights fixed. It places no lower bound on the competitive ratio of arbitrary algorithms.

Keep the notation and the function $f$ through $b$ from the proof. Normalize the horizon to 1 and put
\[
 U(y)=\phi(1/y),\quad U(0)=1,\qquad
 E(t)=\int_0^t(1-U(f^{-1}(s)))\,ds,\qquad
 H(t)=\int_0^t s\,dE(s).
\]
The benchmark positions now have uniform density on $[0,1]$. Position $i$ receives pre-$b$ weight $f'(y)\,dy$ on $f^{-1}(i)\le y\le b$. Its value at cutoff $1$ falls short of $1-i$ by $E(1)-E(i)$. Let
\[
 J(y)=\int_y^1 \rho(1-u)U(u)\,du,\qquad \delta=J(b)-H(1).
\]
The tail budget permits total weight $\rho(1-y)\,dy$ across positions, with unused weight carried forward. Initially take no unused weight at $b$.

**Proposition.** If $\delta<0$ the endpoint demands cannot all be met. If $\delta\ge0$ the largest possible common surplus at cutoff 1 is exactly $\delta$, even allowing arbitrary nonnegative measurable allocations of the tail budget. A schedule paying equal rates to an initial interval of positions attains this value.

**Upper bound.** For any family of tail measures $\mu_i$, with aggregate $\mu=\int_0^1\mu_i\,di$, the budget says $\mu([b,y])\le\int_b^y\rho(1-u)\,du$. As $U$ is nonincreasing, integration by parts bounds its aggregate value by $J(b)$. The total demand is
\[
 \int_0^1(E(1)-E(i))\,di=\int_0^1 s\,dE(s)=H(1).
\]
The minimum surplus cannot exceed the average surplus.

**Attainment.** Both $E$ and $H$ vanish through $a_0=f(j)=sj$ and are strictly increasing thereafter. Write $H^{-1}$ for the inverse on $[a_0,1]$. At time $y$ pay each $i\le\alpha(y)$ weight $\rho(1-y)\,dy/\alpha(y)$, with
\[
 \alpha(y)=H^{-1}\big(\min(J(y),H(1))\big).
\]
This is nonincreasing, and total spending is exactly the permitted rate. With variable $v=J(y)$, the value received by position $i$ is
\[
 \delta+\int_{H(i)}^{H(1)}\frac{dv}{H^{-1}(v)}
 =\delta+\int_{\max(i,a_0)}^1 dE(t)
 =\delta+E(1)-E(i).
\]
Here the substitution uses $dH(t)=t\,dE(t)$. The extra part $\delta$ comes from the interval where $J(y)\ge H(1)$ and every position is paid. This proves the proposition. If there is also carry $C\ge0$ at $b$ and $\delta\ge0$, the optimum increases by exactly $CU(b)$, by the same upper bound and paying the carry equally at $b$.

## Exact margin for the twelve windows

For the data of the proof, [optimum.py](optimum.py) gives
\[
 \begin{aligned}
 .075291757&<H(1)<.075291758,\\
 .078646180&<J(b)<.078646181,\\
 .003354422&<\delta<.003354423 .
 \end{aligned}
\]
It integrates $f(y)f'(y)(1-U(y))$ on $[j,b]$ for $H(1)$ and $\rho(1-y)U(y)$ on $[b,1]$ for $J(b)$. Each piece is a linear polynomial plus a multiple of $1/y$, so the same rational logarithm bounds suffice. The thirteen stopping times leave a surplus above $.0013153$ at the endpoint for the earliest position, with no carry.

## All continuous cutoffs

For these parameters, the optimal allocation also realizes the best uniform relative margin at **every** cutoff. More precisely, give each position $i<z$ the target $(1+\eta)z-i$ for its value under $\phi(z/y)$ at every $0<z\le1$. Among all tail allocations with fixed pre-$b$ weights, the largest possible $\eta$ is
\[
 \min\big(I(j)-1,\delta\big)=I(j)-1,\qquad
 I(j)=s\sum_l w_l\log p_l .
\]
Indeed the endpoint proposition gives the second upper bound. At $z=j$ the tail contributes zero and position zero gets exactly $j I(j)$, giving the first. The same bound follows from arbitrarily small positive positions. The expression for $I(j)$ follows by integrating the linear initial piece in the mass formula of the proof.

For the converse extend $f$ by $f'=\rho(1-y)/\alpha(y)$ past $b$ using the optimal schedule. The ratio $f(y)/y$ remains decreasing there. For $y\ge .60$ this follows from $\rho y(1-y)\le .24\rho<sj\le\alpha(y)$ and $f(y)\ge1$. For $b<y\le .60$ use $\alpha(y)\ge .61$. In fact $f(.32)>.61$ and
\[
 H(.61)\le .61(.61-sj)(1-\phi(1/.32))
   < .10\rho\cdot .30\,\phi(1/.70)\le J(.60),
\]
the last inequality using only the interval $[.60,.70]$. Thus $yf'(y)\le\rho/(4\cdot .61)<1$ there.

The mass argument of §3 now gives $I(z)\ge\min(I(j),I(1))$ with $I(1)=1+\delta$ from position zero. Each position $i$ loses $i-E(i)$ at the start at cutoff 1 and exactly $E(i)$ at the end, by the attained value. At any smaller cutoff both losses only decrease. Its value is therefore at least $z I(z)-i$, proving attainment for all cutoffs.

This describes the continuous allocation. The discrete theorem separately controls the caps, time rounding, integer counts and small horizons.
