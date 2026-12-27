# Wrapped marginal ranks need not have a weak limit in the supremum norm

Michaël Lalancette and Robert Zimmerman, [Conjecture 1, §4.4](https://arxiv.org/html/2509.26635v1#Thmconj1), propose weak convergence of the centered empirical process of wrapped rank sums in the space of bounded functions on $[0,1]$ with the supremum norm. We give a counterexample to this first assertion. The obstruction is that replacing the margins by ranks moves observations from just below one to just above zero, where the true distribution puts much less mass.

There are three complementary results.

* [The weak limit](LIMIT.md) exists exactly when the density has a continuous representative on the circle. We derive the Gaussian law, including the correction at the cut.
* [The coupling rate and local regularity](REGULARITY.md) have separate sharp tests. Under couplings preserving the iid sample law at each size, the requested power improvement over $n^{-1/10}$ is possible exactly for a circular Hölder exponent strictly greater than $1/5$.
* [The interior density estimator](DENSITY.md) satisfies the conclusion of Proposition 12 directly, even for the density used in this counterexample.

**Example and claim.** Take $d=2$, signature $(0,1)$, generator $f(t)=2t$ on $[0,1]$, and, for the conjecture’s interior point, $x=1/2$. With $\{z\}=z-\lfloor z\rfloor$, sample independent pairs $(U_i,V_i)$ from the density
$$
c(u,v)=2\{u-v\},\qquad 0\le u,v\le1.
$$
Both margins are uniform since either coordinate sweeps out a full period. By the same change of variable, $Y_i=\{U_i-V_i\}$ has density $f$ and cdf $F(t)=t^2$ on $[0,1]$. The generator is smooth on the interval, positive at $x$, and has unequal one-sided limits across the wrap. The [model in §4](https://arxiv.org/html/2509.26635v1#S4) permits arbitrary generator densities on the interval. The authors give this triangular density in [§3.1 near Figure 1](https://arxiv.org/html/2509.26635v1#S3.SS1).

Write $R_i,S_i$ for the two marginal ranks. As in [equation (31)](https://arxiv.org/html/2509.26635v1#S4.E31), put
$$
\widehat Y_i=\{(R_i-S_i)/n\},\qquad
B_n(t)=\sqrt n\left(n^{-1}\sum_{i=1}^n\mathbf1_{\{\widehat Y_i\le t\}}-t^2\right).
$$
We will prove, for every $n\ge 2^{42}$,
$$
\Pr\!\left(B_n(8/\sqrt n)-B_n(0)\ge 2^{-15}\right)\ge 2^{-15}. \tag{1}
$$
In particular the laws have no weakly convergent subsequence in the stated space.

**A reversal of the two ranks.** Set $m=\sqrt n$ and $w=1/(128m)$. Freeze a row $i$ at $(u,v)$ in the strip
$$
1/4\le u\le3/4,\qquad 0<v-u\le w.
$$
Use the product law of the other rows as the conditional law. The row itself cancels in the difference of ranks, so $R_i-S_i=A-D$, where
$$
A=\sum_{j\ne i}(\mathbf1_{\{U_j\le u\}}-\mathbf1_{\{V_j\le u\}}),
\qquad D=\sum_{j\ne i}\mathbf1_{\{u<V_j\le v\}}.
$$
Since $c(a,b)+c(b,a)=2$ off a null set, integration over $[0,u]^2$ gives $\Pr(U_j\le u,V_j\le u)=u^2$. Thus each independent summand of $A$ equals $+1$ and $-1$ with probability $u(1-u)$ each, and otherwise vanishes. In particular $A$ is symmetric and
$$
m^2/4\le \sigma^2=\mathbb E A^2=2(n-1)u(1-u)\le m^2/2,
\qquad \mathbb E A^4\le \sigma^2+3\sigma^4\le4\sigma^4.
$$
The fourth moment bound follows by expanding the sum, since each summand has equal second and fourth moments. Cauchy–Schwarz on $\{A^2>\sigma^2/4\}$ gives probability at least $(3/4)^2/4$ for that event. Symmetry then gives $\Pr(A>m/4)\ge9/128$. Also
$$
\Pr(A>8m)\le1/128,\qquad
\Pr(D\ge m/4)\le 4(n-1)w/m\le1/32.
$$
Subtracting these two bounds shows that, throughout the strip,
$$
\Pr(0<R_i-S_i\le 8m\mid U_i=u,V_i=v)\ge1/32. \tag{2}
$$
No independence between $A$ and $D$ is required.

**Counting the reversals.** Let $M$ count the rows in the strip, and $N$ those among them satisfying the rank event in (2). The strip has probability
$p=\frac12\int_0^w2(1-h)\,dh=w-w^2/2\in[w/2,w]$.
By (2) and the binomial law of $M$,
$$
\mathbb E N\ge np/32\ge m/8192,\qquad
\mathbb E N^2\le\mathbb E M^2\le m/128+m^2/128^2\le m^2/8192.
$$
Cauchy–Schwarz applied to $N$ on $\{N\ge m/16384\}$ gives probability at least $(m/16384)^2/(m^2/8192)=2^{-15}$. Each such counted row has $0<\widehat Y_i\le8/m$, so even after excluding all rank ties at zero,
$$
B_n(8/m)-B_n(0)\ge N/m-64/m.
$$
Since $m\ge2^{21}$, this proves (1).

**Why weak convergence fails.** [Section 1.1 of the source](https://arxiv.org/html/2509.26635v1#S1.SS1) specifies the pointwise supremum norm. For fixed $n$ the rank arrays have finite range and measurable fibers. Thus $B_n$ is a Borel random element even in this nonseparable space. All $B_n$ are right-continuous at zero. That property defines a closed set for the supremum norm, so any weak subsequential limit $B$ would have it almost surely. For each fixed $\delta\in(0,1]$ the set
$$
\left\{b:\sup_{0\le t\le\delta}|b(t)-b(0)|\ge 2^{-15}\right\}
$$
is also closed. By (1) and the closed-set inequality for weak convergence, its probability under $B$ would be at least $2^{-15}$ for every $\delta$. Letting $\delta\downarrow0$ contradicts right continuity at zero. $\square$

A coupling with vanishing error in probability would imply weak convergence and is therefore impossible here. The same reversal argument applies to the practical alternative divisor $n+1$, since the strictly positive differences then get smaller and stay strictly positive.

## Scope and checks

[The finite checker](verify.py) uses rational arithmetic for the constants and direct convolution of 12 exact conditional rank laws at smaller sizes. These examples illustrate the reversal mechanism. Inequality (1) for every $n\ge2^{42}$ follows from the proof above.

[WrapMoment](../../lean/WrapMoment.lean) proves the probability inequalities on finite laws from the stated moment, symmetry and deterministic bounds. The conditional pair $(A,D)$ and the pair consisting of $N$ and the increment in (1) each have finite range. [WrapWeak](../../lean/WrapWeak.lean) proves an abstract closed-set obstruction for a sequence of observables with a common Lipschitz bound, including differences of evaluations. Use $b\mapsto b(8/\sqrt n)-b(0)$ for large $n$ and the zero observable at any omitted initial indices. The row model, the verification of the inputs to these lemmas, their application to the rank process, and the three accompanying results are written proofs. Neither module formalizes the whole conjecture.

## Related work

The authors describe preliminary joint work with Bücher, Segers and Volgushev in their remark. The [Waterloo seminar](https://uwaterloo.ca/statistics-and-actuarial-science/events/seminar-michael-lalancette) announces sufficient conditions for convergence on classes of sets. Its abstract does not specify the hypotheses at moving discontinuities. The counterexample addresses the unrestricted assertion printed in the paper. Two other studies of these copulas concern [relative mixing of a Markov chain](https://github.com/SCOPE-Science/SCOPE2026/blob/213b68b61c092f4355816dd0f2f5120641e70332/2026/11/22/arbitrarily-delayed-relative-mixing-in-doeblin-circle-copula-pro--a56d69cbdd15/RESULT.md) and [population rank correlations](https://github.com/SCOPE-Science/SCOPE2026/blob/213b68b61c092f4355816dd0f2f5120641e70332/2026/11/22/sharp-conditional-kendall-spearman-envelope-for-wrapped-sum-copu--5d9bc352d00c/RESULT.md). Here rows are iid and the question is process convergence after estimating each marginal by ranks.
