# Failure under a common unit increase from dimension 1,166,905

[Lean theorem](../../lean/UniformAnswer.lean) · [Fixed rates](../../lean/UniformFixed.lean) · [Rational check](check_common.py)

**✅ Fully Lean verified · Unrefereed**

For each $n\ge 1\,166\,905$, there are positive, nondecreasing rate vectors
$\lambda,\mu$ of length $n$ with $\mu_i=\lambda_i+1$ for which the likelihood
ratio of the original maximum to the shifted maximum decreases between two
positive times. This strengthens the counterexamples to [Wang and Cheng,
equation (2)](https://www.columbia.edu/~bc2159/LR5.pdf#page=2). The all-ones
increment is a basic $\ell$-vector, with the cut at $p=n$.

## The fixed example

Use $m=1\,166\,904$, $B=1\,768\,650\,000$, $t=10^{-8}$. Let $\lambda$
consist of one rate $1$ and $m$ rates $B$, and put $\mu=\lambda+\mathbf 1$.
For the maximum of independent exponential variables with rates $r_i$,
the CDF $P_r$ is the product of $1-\exp(-r_i t)$. Write $f_r=P_r'$ and
$$
 A_r=\sum_i \frac{r_i}{e^{r_i t}-1},\qquad
 B_r=\sum_i \frac{r_i^2 e^{r_i t}}{(e^{r_i t}-1)^2}.
$$
On positive times $P_r, A_r$ and $f_r=P_r A_r$ are positive. Since
$A_r'=-B_r$, the density score is $J_r=f_r'/f_r=A_r-B_r/A_r$.

[UniformExp](../../lean/UniformExp.lean) encloses each of the four exponentials
between adjacent multiples of $10^{-50}$. For each exponent $x$ the initial
bounds at $z=x/2^{216}$ come from $1+z\le e^z\le 1/(1-z)$.
Squaring 216 times with outward integer rounding gives the required bounds by
kernel reduction. [UniformScore](../../lean/UniformScore.lean) bounds the
sums and uses the monotonicity of $A-B/A$ in each argument to prove
$J_\lambda<J_\mu$. Thus
$$
 (f_\lambda/f_\mu)'=(f_\lambda/f_\mu)(J_\lambda-J_\mu)<0
$$
at the displayed time. A nondecreasing function cannot have negative derivative
at an interior point.

As an independent check, `python3 -IBO check_common.py` uses a degree-160
exponential series with a geometric majorant for its tail. It verifies
$-8493115820<10^{18}(J_\lambda-J_\mu)<-8493115819$ by rational arithmetic.
The narrow numerical interval is separate from the formal sign proof.

## One more component

Choose positive times $t_1<t_2$ witnessing a strict drop in the ratio. Append
rate $z$ to $\lambda$ and $z+1$ to $\mu$. This preserves sorted order for
large $z$. The new numerator density is
$$
 f_\lambda(t)(1-e^{-zt})+P_\lambda(t)\,z e^{-zt}.
$$
At either fixed time it is positive and converges to $f_\lambda(t)$ as
$z\to\infty$. The denominator has the same properties with $z+1$ and $\mu$.
Both new ratios converge to their original values, so the strict drop persists
for all sufficiently large $z$. [UniformPad](../../lean/UniformPad.lean) and
[UniformStep](../../lean/UniformStep.lean) prove this step, which iterates to
all larger dimensions.

This argument proves the failure side. Establishing validity in smaller
dimensions requires a separate proof.
