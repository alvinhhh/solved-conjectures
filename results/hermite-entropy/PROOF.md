# A Gaussian entropy bound at the first differing moment

Let $G$ have the standard normal law $\gamma$, with density $\varphi$.
Use natural logarithms, and write $D(X\Vert\gamma)$ for the relative
entropy of the law of $X$ with respect to $\gamma$, allowing $+\infty$.

**Theorem.** Let $m\ge2$ be even. Suppose $X$ has a finite absolute
moment of order $m$ and agrees with $G$ in every moment of order
less than $m$. If $\Delta=\mathbb E G^m-\mathbb E X^m>0$, then

$$
 D(X\Vert\gamma)\ \ge\ \frac{\Delta^2}{2m!}.
$$

In particular let $X_i$ be independent copies of $X$ and
$U_n=(X_1+\cdots+X_n)/\sqrt n$. For **every** positive integer $n$,

$$
 n^{m-2}D(U_n\Vert\gamma)\ \ge\
 \tfrac12\big(\mathbb E H_m(X)\big)^2,
 \qquad H_m(x)=\operatorname{He}_m(x)/\sqrt{m!}.
$$

This answers the all-sample-size question following (13) in
[Harremoës, Johnson and Kontoyiannis, *Thinning and Information Projections*,
§VII, pp. 8–9](https://arxiv.org/pdf/1601.04255v1#page=8) with orthonormal
Hermite polynomials. The normalization matters, as explained below.
We make no claim about the separate question of rate sharpness under weak
regularity assumptions.

## From sample size one to all sample sizes

The monic probabilists' Hermite polynomials are given by

$$
 e^{tx-t^2/2}=\sum_{j\ge0}\operatorname{He}_j(x)t^j/j!.
$$

Taking the Gaussian expectation of the product of the generating functions
with parameters $t,s$ gives $e^{ts}$. Thus the $H_j$ are orthonormal and
have mean zero for $j>0$. By triangularity, the source condition that
the first nonzero positive-degree Hermite expectation occurs at $m$ and
is negative is exactly the hypothesis above, with

$$
 \tau=-\mathbb E H_m(X)=\Delta/\sqrt{m!}.
$$

In a multinomial expansion of the $j$th moment of $U_n$, compare each
term with the corresponding term for independent standard normals.
For $j<m$ they agree. For $j=m$ only the $n$ terms putting all the
power on one variable can differ, giving deficit $n^{1-m/2}\Delta$.
A negative Hermite expectation at even order already implies the
required finite absolute moment, since the polynomial is bounded below
and grows like a positive multiple of $|x|^m$. For $m\ge4$ the lower
moments force mean zero and variance one. At $m=2$ we also allow
variance below one and divide the sum by $\sqrt n$ as above.
The normalized Gaussian sum is standard normal. The second conclusion
therefore follows by applying the first to $U_n$.

## How large a deficit must be handled?

Put $m=2\ell$. Since $\operatorname{He}_\ell^2$ is monic of degree $m$,

$$
 0\le \mathbb E[\operatorname{He}_\ell(X)^2]=\ell!-\Delta,
 \qquad 0<\tau\le \binom{m}{\ell}^{-1/2}.
$$

This restriction uses the lower moments. A test against a single Hermite
polynomial for an arbitrary law would have to cover a different range.

## A polynomial test with a free lower-order part

Take a real polynomial $P$ of degree $m$ with leading coefficient
$1/\sqrt{m!}$. We may change **every lower coefficient** without changing
$\mathbb E P(G)-\mathbb E P(X)=\tau$. The remaining task is to make its
exponential remainder small. Define

$$
 \Psi(s)=e^{-s}-1+s,\qquad
 F(s)=2\int_0^1(1-z)e^{-zs}\,dz,\qquad
 I_P(v)=\mathbb E[P(G)^2F(vP(G))].
$$

Then $F(0)=1$ and $s^2F(s)=2\Psi(s)$ by integration.
The function $F$ is positive, decreasing and convex. For $v\ge0$,
$I_P(v)$ is finite and convex in $v$. Indeed $P$ is bounded below
since it has even degree and positive leading coefficient, and $P^2$
is Gaussian integrable. Convexity applies pointwise before integration.

It suffices to find, for each admissible $\tau$, a polynomial with
$I_P(\tau)\le1$. To see this, discard the immediate case of infinite
divergence and write $u=d\mathcal L(X)/d\gamma$. The tangent to
$u\log u-u+1$ at $e^{-s}$ gives
$u\log u-u+1\ge s(1-u)-\Psi(s)$, including at $u=0$ by continuity.
Set $s=\tau P(x)$ and integrate against $\gamma$. All terms are integrable
by the moment assumptions and the lower bound on $P$, so

$$
 D(X\Vert\gamma)\ \ge\
 \tau^2-\mathbb E\Psi(\tau P(G))
 =\tau^2\big(1-I_P(\tau)/2\big).
$$

## Construction of the tests

For sufficiently small deficits the orthonormal Hermite polynomial works.
At larger deficits a single negative lobe can cost too much under
exponentiation. We keep the monic recurrence up to a selected degree
and then hold its coefficient fixed. The new polynomial retains the
moment gap and changes its behavior near and beyond the turning point.

* **Even orders from 2 to 158.** The [finite argument](FINITE.md)
  specifies the polynomials and proves coverage. The [data](grid.json)
  give 450 closed intervals with adjacent endpoints. Each uses one
  polynomial at both ends. At zero the integral is exactly one. The other
  821 endpoint tests, counting shared endpoints with their respective
  polynomials, all give upper bounds below one. Convexity supplies every
  intervening real deficit. The [first verifier](finite_check.py) integrates
  polynomial moments exactly up to Gaussian tail functions and bounds
  $F$ by chords. The [second verifier](verify.py) uses
  [Taylor enclosures with Cauchy remainders](ALTERNATE.md). It proves the
  stronger common upper bound $920127437/10^9$ at the positive endpoints.
* **Every even order from 160 onward.** The [analytic argument](EFFECTIVE.md)
  uses the Hermite differential equation to control the turning region.
  Outside the small-deficit case it chooses an integer $k$ and uses the
  Chebyshev expression (6) there. Equivalently, in the monic recurrence
  $A_{j+1}=xA_j-jA_{j-1}$ keep the usual coefficients through $j=k$,
  then replace $j$ by $k+1/2$. This follows from the Chebyshev recurrence
  and the two initial values $A_k=\operatorname{He}_k$,
  $A_{k+1}=\operatorname{He}_{k+1}$. The rotation estimate inside the
  turning points and the exterior tail estimate together give
  $I_P(\tau)\le1$ uniformly. Both numerical tables have a short
  [rational arithmetic check](check_constants.py).

These ranges exhaust the orders and prove the theorem.

## Which Hermite convention?

At standard deviation one the variance example in §VII uses $H_2=(x^2-1)/\sqrt2$. The product
formula in the same section instead has the monic coefficients.
Indeed $\operatorname{He}_1^2=\operatorname{He}_2+1$, whereas
$H_1^2=\sqrt2 H_2+1$. Formula (13) with the variance example's
normalization is exactly the assertion proved here. Equivalently one
can use monic Hermites and divide the squared expectation by $2m!$.
At order four this gives the known coefficient $1/48$ for the squared
excess kurtosis.

If one uses the monic polynomial **without** changing the printed
denominator $2$, the statement is false. At $m=2$, $n=1$ take
$X\sim N(0,1/2)$. The first moment agrees and the monic second expectation
is $-1/2$. Integrating the log density ratio
$(\log 2-x^2)/2$ gives $(\log 2-1/2)/2<1/8$, since
$e^{3/4}>1+3/4+(3/4)^2/2>2$. The distinction persists even if
unit variance is required. Let $S$ be a fair sign independent of $G$
and put $X=\sqrt{7/8}\,S+G/\sqrt8$. The law is symmetric with variance
one and fourth moment $3-2(7/8)^2$, so
$\mathbb E\operatorname{He}_4(X)=-49/32$. Each conditional Gaussian
has second moment one and variance $1/8$, hence divergence
$(\log 8)/2$ by integrating the log density ratio. Convexity of
$u\log u$ applied to the two densities relative to $\gamma$ gives

$$
 D(X\Vert\gamma)\le(\log 8)/2<9/8<2401/2048
   =(\mathbb E\operatorname{He}_4(X))^2/2 .
$$

This smooth law meets the matching hypotheses at $m=4$ and refutes
the monic reading at $n=1$ even for standardized sums.

## Prior results and scope

The authors state that Theorem 23 gives the eventual bound and note
the earlier fourth-order result. The argument here does not use any
uniformity in the neighborhood in that theorem. See also
[Harremoës and Vignat, Corollaries 13 and 20 and §V](https://arxiv.org/pdf/1102.2536v1#page=5).
Their numerical obstruction at order six concerns a bound imposed using
a single Hermite moment. That condition does not impose the lower-moment
equalities used here. The present proof uses those equalities both in
bounding the deficit and in changing the test polynomial.

Later treatments include [Harremoës, Theorem 9](https://arxiv.org/pdf/2202.02668v1)
on a neighborhood of zero and [Harremoës, §5.6, equations (130)–(131)](https://www.mdpi.com/1099-4300/27/2/102)
on the fourth-order bound. For asymptotic results see
[Bobkov and Götze, §7](https://doi.org/10.1214/25-PS30). The contribution
claimed here is the full range of deficits in every higher even order
under lower-moment matching. Searches of the source and its citations,
later papers, preprints and public problem catalogues through 31 December
2026 did not locate this conclusion. No priority claim is made for
the cases $m=2,4$.
