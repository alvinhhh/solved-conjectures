# Which marginals are worst for limited independence?

For a vector $p\in[0,1]^n$ let $\mathcal P(p)$ be the laws of random
subsets of $[n]$ with inclusion probabilities $p_i$. Write
$\mathcal I_t(p)$ for the laws in $\mathcal P(p)$ whose indicators are
$t$-wise independent. For a nonnegative, monotone, submodular function $f$
write $f^+(p)=\max_{P\in\mathcal P(p)}\mathbb E_P f$. Define
$$
 \beta_t(p)=\sup_{Q\in\mathcal I_t(p)}\
 \inf_{f\,:\,f^+(p)>0}\frac{\mathbb E_Q f}{f^+(p)}.
$$
Thus one law $Q$ must work for **every** objective and every comparison
law with marginals $p$. This order of choices matters.

[Reperta Laboratory and Jehu Lara, §10, p. 17](https://hexagonmath.org/pdf/2612.07678v1#page=17)
ask whether the constant they found for equal marginals in Theorem 3
also governs arbitrary marginal vectors. We prove that it does.
We also compute the correction for each limiting distribution of
rescaled marginals.

## Statement

Fix an integer $t\ge2$. Put
$$
 s=\lceil t/2\rceil,\quad c=\frac{s!}{(2s)!},\quad
 \Lambda=n^{1/(s+1)},\quad\varepsilon=\Lambda^{-s},\quad
 a_*=(2sc)^{1/(s+1)},\quad K_s=\frac{(s+1)a_*}{2se}.
$$
Then
$$
 \inf_{p\in[0,1]^n}\beta_t(p)
 =1-\frac1e+K_s\varepsilon+o(\varepsilon). \tag{1}
$$
A sequence of vectors attains this expansion if and only if,
for every $\delta>0$, all but $o(n)$ entries satisfy
$|p_i/\varepsilon-a_*|\le\delta$. In particular $K_1=1/e$.

More precisely, set $a_i=p_i/\varepsilon$ and suppose
$\nu_n=n^{-1}\sum_i\delta_{a_i}$ converges weakly on the compactified
half-line $[0,\infty]$ to $\nu$. Equivalently, one can use the coordinate
$a/(1+a)\in[0,1]$. On $(0,\infty)$ let $dR(a)=a\,d\nu(a)$. Then
$$
 \lim_{n\to\infty}\frac e{\varepsilon}
       \left(\beta_t(p)-(1-e^{-1})\right)
 =F(\nu):=\inf_{\substack{g\ge0\\\int g\,dR=1}}
 \left\{\frac12\int ag\,dR+c\left(\int g^2\,dR\right)^s\right\}. \tag{2}
$$
An infimum over the empty family is $+\infty$. This occurs exactly when
$\nu$ is supported on $\{0,\infty\}$. Otherwise a bounded density
supported on a finite interval gives a finite value.

## Proof of the profile formula

For lower bounds it suffices to work with $f(\varnothing)=0$ and
$f^+(p)=1$. Indeed subtracting the constant $f(\varnothing)$ preserves
monotonicity and submodularity. Adding it back can only improve any
guarantee at most one. If the remainder has zero optimal expectation
there is nothing to prove. Otherwise divide by that expectation.

The upper bound in (2) is proved in [Tests and the optimizer](PROFILE.md).
It uses a randomly chosen prefix in each of several bins of nearly equal
marginals. The test charges a set for hitting the prefix, with fractional
credit for the rest of the bin. Stopping the prefix by total probability
makes the unrestricted optimum close enough to one. The probability of
missing all prefixes reduces to the exponential of a single linear
statistic, with a correction for sampling without replacement. Polynomial
interpolation bounds its expectation for any admissible $Q$. The same
chapter identifies the minimizing density, which supplies a direction
for the lower bound.

For the lower bound, fix $A>0$. Partition $[0,A)$ into finitely many
half-open intervals with left endpoints $l_b$. Let $C_b$ consist of
the indices $i$ with $a_i$ in interval $b$, and let $C_h$ consist of
the remaining indices, with $l_h=A$. Call the first bins light and the
last one heavy. Keep empty bins. Round each
$\Lambda^{-1}\sum_{i\in C_b}p_i$ for a light bin **up** to a positive
multiple $r_b$ of a fixed small number, using the first multiple for zero.
The sum before rounding is at most $A$, so there are only finitely many
possible $r$. Put $\lambda_b=r_b\Lambda$ and choose a nonnegative
direction $w$ satisfying $\sum_{b\ne h}r_b w_b^2\le1$, $w_h=0$.
The direction can depend on $r$.

Fix $0<\kappa<1$ and $T\ge1$. The following five steps construct and
analyze the common law.

1. [Matching count moments](MOMENT.md). Start with independent Poisson
   counts of means $\lambda_b$. A smooth positive weight $\phi$ changes
   their moments through order $2s$ by exactly the contribution of a
   second component of mass $\omega=(1-\kappa)s!\varepsilon/T^{2s}$.
   The direction of this change is $w$.
2. [From counts to subsets](LIFT.md). A multilinear evaluation, initially
   a signed formula, gives a positive central measure. The second component
   restores exact $2s$-wise independence. Repeated selections in a bin pay
   for extra draws of mean $(1-o(1))\lambda_b\varepsilon l_b/2$ without
   lowering the expected payoff. This is where the linear term in (2)
   enters. These means need not vanish when $t=2$.
3. [Comparing with copies](COPY.md). For the analysis only, take samples
   from a maximizing law for $f$. Replacing the draws by independent
   copies restricted to individual bins gives a lower bound on payoff.
4. [Expanding the deficit](EXPANSION.md). A product Charlier expansion
   extracts the contribution of the changed count moments with an error
   $o(\varepsilon)$ uniform in $f$. The term of order $2s$ remains
   after $T\to\infty$ and produces the second term in (2).
5. [Passing to the limit](LIMIT.md). Equality in the leading-order
   differential inequality forces a mixture indexed by the probability
   simplex of the bins. The optimizing direction from the upper bound
   controls **every** member of that mixture. Refining the bins proves
   the lower bound in (2), including the case $F=+\infty$.

These arguments extend the count construction, multilinear lift,
comparison and moment estimates in [§7 and Proposition 18 of the source](https://hexagonmath.org/pdf/2612.07678v1#page=9).
The count construction uses only $p$ and the fixed parameters. All
limits in $n$ precede the removal of the auxiliary parameters.

## Worst profiles and stability

For $a\in(0,\infty)$ put
$$
 q=\int (a/a_*)e^{1-a/a_*}\,d\nu(a),
$$
extending the integrand by zero at both endpoints. It is at most one,
with equality only at $a=a_*$. Suppose $q>0$. For any competitor in (2)
of finite cost, let $d\theta=g\,dR$, $x=\int a\,d\theta$ and
$V=\int g^2\,dR$. Cauchy–Schwarz followed by Jensen's inequality gives
$$
 a_*q V\ \ge\
 \left(\int e^{(1-a/a_*)/2}\,d\theta\right)^2
 \ \ge\ e^{1-x/a_*}.
$$
Using $c/a_*^s=a_*/(2s)$ and $e^z\ge1+z$ at
$z=s(1-x/a_*-\log q)$ yields
$$
 x/2+cV^s\ \ge\ x/2+\frac{a_*}{2s}e^z
 \ \ge\ eK_s+\frac{a_*}{2}\log(1/q).
$$
When $q=0$ formula (2) gives $+\infty$. Thus $F(\nu)\ge eK_s$,
strictly unless $\nu=\delta_{a_*}$. For that point mass the density
$1/a_*$ attains equality.

Taking all marginals equal to $a_*\varepsilon$ proves the upper bound
in (1) for large $n$. A violation of its lower bound along a subsequence
would persist on a further subsequence along which the empirical laws
converge, by compactness. This contradicts (2) and the last inequality.
The same subsequence argument forces every limit of a minimizing
sequence to be $\delta_{a_*}$. Conversely convergence to this point mass
suffices by (2). This is exactly the stated condition on the entries.
$\square$
