# The scalar bound is best possible

The [finite potential bound](PROOF.md#a-finite-potential) is sharp as an inequality about sequences for each real $n\ge1$. This statement concerns the two scalar hypotheses alone. It does not assert that policy iteration realizes extremal sequences.

Take $A>1$, a positive integer $k$, $b_t=1$ and
\[
 R_0=A,\qquad R_{1+j}=n^{-j/k}\quad(0\le j\le k),\qquad R_{k+2}=0.
\]
At each step before the final zero put $\Delta_t=R_t/n$. For $0\le f<t\le k+1$,
\[
 b_f(R_{f+1}-R_t)\le 1-R_t\le (n-1)R_t=n(n-1)\Delta_t,
\]
since $R_t\ge 1/n$. The sum of the normalized charges equals
\[
 n\big(1-1/A+k(1-n^{-1/k})+1\big).
\]
Letting $A,k\to\infty$ yields $n(2+\ln n)$ by the derivative of the exponential at zero. When $n=1$ the middle terms are identically zero and the same conclusion holds.

There are also entirely rational examples for rational $n$. Use $R_{1+j}=1-(1-1/n)j/k$ instead. The middle term divided by $n$ is now a right-endpoint Riemann sum for $1/x$ on $[1/n,1]$. Its deficit from $\ln n$ is at most $(1-1/n)(n-1)/k$, by subtracting the two endpoint sums. The complete deficit is at most $n/A+(n-1)^2/k$.
