# Integrable endpoints and the call deficit

This supplement uses the notation and Mellin transform of [the branch comparison](PROOF.md).

Put $A=1/\alpha$, $\delta=\alpha-1$, $L(u)=\sin(\pi u)/(\pi u)$ with $L(0)=1$, and $m=\mathbb E X$. In the branch normalization of (1), $m=\Gamma(1-A)L(\rho)$ and $Y=X/m$. For a real positive moment of order $s<\alpha$, substituting $v=t^d$ in the positive moment integral in that proof and integrating by parts gives $\mathbb E Z_d^q=\Gamma(1-q/d)/\Gamma(1-q)$ for $0<q<d$. This proves the formula for the mean directly. The same integral, or analyticity on $0<\Re s<\alpha$ by moment domination, gives $M(s)=\Gamma(1-As)\Gamma(1+s)L(\rho s)$ there.

At the left corner $\rho\to0,\alpha\to1$ we have $m\sim1/\delta$ and $X$ tends in law to a ratio of two independent mean-one exponentials by (1) on the imaginary axis. Hence $Y\to0$ in probability while $\mathbb E Y=1$. For every fixed $t>0$ one has the sharper formula
$$
 \mathbb E\min(Y,t)=\delta\log(t/\delta)+o(\delta).
$$
In particular $\mathbb E(Y-t)_+\to1$. No integrable law can dominate this family in convex order because its own call expectation must vanish as $t\to\infty$. This applies even to prospective endpoint laws that can take negative values.

To see the rate, integrate $t(m t)^{-s} M(s)/(s(1-s))$ on $\Re s=1/2$ with measure $ds/(2\pi i)$. The scalar formula follows by Mellin inversion of $\min(x,1)$, and interchange follows from the absolute integrability of the kernel and the finite half moment. Shift to $\Re s=3/2$, taking $1<\alpha\le9/8$ and $0<\rho\le1/4$ so that $1<\alpha<3/2<2\alpha$. Stirling's formula in this strip gives a uniform polynomial times $\exp(-\pi(1+A-2\rho)|\Im s|/2)$ at large imaginary part. The new line stays uniformly away from the poles. Subtracting the two residues at $1$ and $\alpha$ gives
$$
 \mathbb E\min(Y,t)
 =1-(mt)^{-\delta}\frac{\Gamma(1+\alpha)L(\rho\alpha)}{\delta m}+O_t(m^{-3/2}).
$$
The ratio here is $1+O(\delta^2+\delta\rho^2)$. Indeed the gamma part reduces to $\Gamma(1+\delta)/\Gamma(1+\delta/(1+\delta))$ by recurrence, and $(\log L)'(u)=O(u)$ at zero. Expansion of the exponential now gives the displayed rate, with no required relative speed of approach to the corner. The argument is uniform on compact intervals of positive strikes.

At the right corner $X\to1$ in probability by (1). Whenever $(1-A)/(1-\rho)\to d$, one has $Y\to d$ in probability, since $1/m\sim(1-A)/(1-\rho)$. Along an ordered path with the prescribed midpoint the right boundary is eventually compulsory by (3), so $A=\rho$ and $d=1$. Then $Y\to1$ in mean by $\mathbb E|Y-1|=2(1-\mathbb E\min(Y,1))$. Jensen adjoins the constant one, and it is the only possible equal-mean right endpoint by testing $|x-1|$. On that boundary $\mathbb E Y^2=2\Gamma(1+\rho)^2/\Gamma(1+2\rho)$, giving $\operatorname{Var}Y\sim 1-\rho$.

## Where the missing mean goes

Return to the left corner, with $\rho\to0$ and $\alpha\to1$. Let $\widehat{Y}$ have the size-biased law of $Y$. Then $\delta\log \widehat{Y}$ tends in distribution to an exponential of mean one. Indeed, for fixed real $v$ its characteristic function equals
$$
  m^{-iv\delta}M(1+iv\delta)/M(1)\ \longrightarrow\ (1-iv)^{-1}.
$$
Here $\delta\log m\to0$, and $1-A(1+iv\delta)=A\delta(1-iv)$, so only the gamma factor near zero contributes to the limit. In particular, for any positive strikes $t_\delta$ with $\delta\log t_\delta\to z$,
$$
 \mathbb E (Y-t_\delta)_+ \longrightarrow \exp(-\max\{z,0\}).
$$
To see this, write the expectation as $\mathbb E(1-t_\delta/\widehat Y)_+$ and bound it above by $\Pr(\widehat Y>t_\delta)$ and below by $(1-e^{-\eta/\delta})\Pr(\widehat Y>t_\delta e^{\eta/\delta})$ for fixed $\eta>0$. Then let $\eta$ decrease to zero. Thus the relevant strike scale for a fixed share of the mean is exponential in $1/\delta$.


## Exact location of the uniform error

Over all positive strikes $t$, the largest absolute error between the call curve $\mathbb E(Y-t)_+$ and $\min(1,t^{-\delta})$ is attained only at $t=1$ for all sufficiently small $\delta,\rho$. It is $\delta\log(1/\delta)+o(\delta)$. Indeed for $0<t\le1$ the error is the strictly increasing function $\mathbb E\min(Y,t)$, since $Y$ has unbounded support by its moment cutoff. For $t\ge1$ shift the same contour to $5/2$, say for $1<\alpha\le9/8,\rho\le1/4$. Write
$$
 C=m^{-\delta}\frac{\Gamma(1+\alpha)L(\rho\alpha)}{\delta m},
 \qquad
 B=m^{-2\alpha}\frac{\Gamma(1+2\alpha)L(2\rho\alpha)}{2(2\alpha-1)}.
$$
The pole at $2\alpha$ has gamma residue $\alpha$. The signed difference on this range is
$$
 t^{-\delta}-\mathbb E(Y-t)_+
   =(1-C)t^{-\delta}+B t^{1-2\alpha}
      + O(m^{-5/2}t^{-3/2}).
$$
The same bound holds for the remainder after applying $t\,d/dt$ by exponential decay along the new line. Now $1-C\sim\delta\log(1/\delta)$, $B\ge0$ and $m\sim1/\delta$. The derivative of the first term with respect to $\log t$ is negative with magnitude $\delta(1-C)t^{-\delta}$, which dominates the error uniformly. Thus the signed difference decreases to zero on $[1,\infty)$, proving the claim.
