# Formal scope of the queueing calculations

The two independent Lean modules cover parts of the [fixed-state](joint.md) and [stationary](stationary.md) proofs.

* [ExternalityKernel](../../lean/ExternalityKernel.lean) proves the identities for any finite list of record jumps, including ties. Theorems `lcfs_finite_transform` and `finiteJump_transform_nat` give the duration-window sum and integrated count process. Theorem `integral_h_rpow` evaluates the integral of the FCFS weight to any positive real power as $x^\nu(v+x/(\nu+1))$.
* [ExternalityTime](../../lean/ExternalityTime.lean) proves the truncated-moment upper estimate for a finite measure supported on nonnegative times with tail $H(u)=\mu((u,\infty))$ positive for $u>0$ and regularly varying with exponent $-a<0$. Theorem `tendsto_independent_time` proves $\int p(u,t)\,d\mu(t)=o(H(u))$ for a measurable conditional probability kernel bounded by $C((1+t)/u)^q$, $q>a$, with uniform decay on each middle range $\delta u<t\le Mu$. The assumption that the time is independent enters when identifying the deviation probability with this integral in the [stationary proof](stationary.md).

The stochastic representations, busy-period tail, verification of the model-specific kernel hypotheses, index-one case and final distributional limits are outside Lean. The [written proofs](PROOF.md) also establish the [random-list formula and renewal series](stationary-joint.md).
