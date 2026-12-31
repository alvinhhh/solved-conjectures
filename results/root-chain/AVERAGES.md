# An optimal correction from three averages

With the [notation of the proof](PROOF.md), put
$$
\kappa=L(1)=\frac23(3\sqrt3-2\sqrt2-1).
$$
For every $x\ge1$ we have the stronger bound
$$
L(x)\le \frac{1-(1-\kappa)/x}{\sqrt x}.
$$
The coefficient $1-\kappa$ is the largest possible in this form, by equality
at $x=1$. It is positive since $6\sqrt3<5+4\sqrt2$, as is seen by squaring
and using $51^2<40^2\cdot2$.

## Averaging the same function

For $f(y)=y^{-1/2}$, elementary integration gives
$$
\begin{aligned}
L(x)&=\frac12\int_0^1\int_{-1}^1 f(x+s+t)\,dt\,ds,\\
U(x)&=\int_{-1}^1 (1-|t|)f(x+t)\,dt,\\
c-a&=\frac12\int_{-1}^1 f(x+t)\,dt .
\end{aligned}
$$

Indeed, the first inner integral divided by two equals
$\sqrt{x+s+1}-\sqrt{x+s-1}$. For the second identity split the integral
at zero and integrate by parts using the primitive $2\sqrt{x+t}$.
The endpoint $x=1$ is valid by improper integration, or by monotone
convergence as $x$ decreases to one.

Set $z=1/x$. For $v>-1$, convexity yields
$$
(1+zv)^{-1/2}\le (1-z)+z(1+v)^{-1/2}.
$$
Take $v=s+t$ and average over the first rectangle. The excluded corner
has area zero, and the right side is integrable. This proves
$\sqrt x\,L(x)\le1-z+z\kappa$.

## The upper terms

Let $h(t)=(f(x+t)+f(x-t))/2$ for $0\le t<1$.
Its derivative is strictly positive for $0<t<1$ because $f'$ is
strictly increasing. Thus $U(x)=2\int_0^1(1-t)h(t)\,dt>h(0)$.
Pairing $t$ with $1-t$ gives
$$
c-a-U(x)=\int_0^{1/2}(1-2t)\bigl(h(1-t)-h(t)\bigr)\,dt>0.
$$

After multiplication by $\sqrt x$ each of the original three averages
has integrand $(1+v/x)^{-1/2}$ with $-1\le v\le2$. This tends uniformly
to one as $x\to\infty$. Each averaging weight has total mass one, so
all four members of the chain are asymptotic to $x^{-1/2}$. In
particular the factor $2/3$ cannot be increased, nor can the factor
$4/3$ be decreased while retaining the bound on $1/\sqrt x$.
