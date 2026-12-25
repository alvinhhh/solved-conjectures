# Convex order and independent multipliers for one-sided stable branches

Use the conventions in [Simon, §7, (7.1)](https://arxiv.org/pdf/1310.1888v2#page=24). The stability parameter is $\alpha$, the positivity parameter is $\rho$, and the branch is the distribution conditioned to be positive. We write $A=1/\alpha$ in the calculations. For each of the two branches assume
$$
 1<\alpha_i\le2,\qquad 1-A_i\le\rho_i\le A_i,\qquad A_i=1/\alpha_i.
$$
Thus $1/2\le A_i<1$, $0<\rho_i<1$. Let $X_i=X_+(\alpha_i,\rho_i)$ and $Y_i=X_i/\mathbb E X_i$. Positive scale choices for $X_i$ have no effect on $Y_i$.

**Theorem.** Consider the following conditions.

1. There is a positive mean-one random variable $V$, independent of $Y_2$, with $Y_1\overset d=Y_2V$.
2. The inequalities $\rho_1\le\rho_2$ and $(\alpha_1\le\alpha_2\ \text{or}\ \alpha_2\rho_2=1)$ hold.
3. $Y_2\le_{\rm cx}Y_1$.

Then 1 and 2 are equivalent without any ordering assumption, and imply 3. If $\rho_1\le\rho_2$ is given, all three are equivalent. In particular this classifies **every** pair that can occur in a left-to-right convex-order comparison of the kind requested on [p. 26](https://arxiv.org/pdf/1310.1888v2#page=26). The statement does not decide all convex-order pairs traversed in the opposite direction.

## The Mellin identity

Let $Z_d$ have Laplace transform $\exp(-t^d)$ for $0<d\le1$, taking $Z_1=1$. All factors in any product below are independent. Simon's Proposition 7 gives
$$
 X_i\overset d=(Z_{\rho_i/A_i}/Z'_{\rho_i})^{\rho_i}.
$$
For $\Re s=0$ the Mellin transform therefore satisfies
$$
 M_i(s)=\mathbb E X_i^s
  =\frac{\Gamma(1-A_i s)\Gamma(1+s)}
  {\Gamma(1-\rho_i s)\Gamma(1+\rho_i s)}. \tag{1}
$$
Indeed for $\Re u>0$, gamma integration of the Laplace transform gives $\mathbb E Z_d^{-u}=\Gamma(1+u/d)/\Gamma(1+u)$, and dominated convergence extends this to $\Re u=0$. This proves (1) on the entire line we use, without taking positive moments by analytic continuation. Equality on that line determines the law by applying characteristic-function uniqueness to the logarithm.

For $0<d<1$, a real positive moment $\mathbb E Z_d^q$ is finite exactly for $q<d$. For $0<q<1$ this follows from
$$
 \mathbb E Z_d^q
 =\frac{q}{\Gamma(1-q)}
 \int_0^\infty (1-e^{-t^d})\,t^{-1-q}\,dt ,
$$
by Tonelli and the corresponding identity for a constant, obtained by integration by parts. Higher moments diverge by comparison on $[1,\infty)$. All negative moments exist. Consequently $X_i$ has moments of every positive order if $\rho_i=A_i$, and otherwise exactly of orders $0<q<\alpha_i$. In particular all the means used here are finite and positive.

## Construction of the multiplier

Suppose 2. If $A_1\ge A_2$, put $r=\rho_1/\rho_2$ and take
$$
 W=Z_{A_2/A_1}^{A_2}(Z_r/Z'_r)^{\rho_1}.
$$
The first factor contributes $\Gamma(1-A_1s)/\Gamma(1-A_2s)$ to its Mellin transform. The ratio contributes
$$
 \frac{\Gamma(1-\rho_2s)\Gamma(1+\rho_2s)}
      {\Gamma(1-\rho_1s)\Gamma(1+\rho_1s)} .
$$
Together these give $M_1(s)/M_2(s)$.

If the second branch is on the right boundary $\rho_2=A_2$, we can instead take
$$
 W=Z_{\rho_1/A_1}^{\rho_1}(Z'_{\rho_1/\rho_2})^{-\rho_1}.
$$
Indeed (1) now has $M_2(s)=\Gamma(1+s)/\Gamma(1+\rho_2s)$, and cancellation gives the required ratio again. This formula includes $A_1<A_2$. When the first point is also on the right boundary, only the negative power remains. The resulting boundary comparison already occurs in [Simon's Theorem B](https://arxiv.org/pdf/1310.1888v2#page=3).

Thus $X_1\overset d=X_2W$ with independent factors. It follows by Tonelli that $\mathbb E W=\mathbb E X_1/\mathbb E X_2\in(0,\infty)$. Now take $V=W/\mathbb E W$. This proves 1. The mean-one multiplier argument is [Castillo, Ferreira and Simon, Lemma 1](https://arxiv.org/pdf/2512.04940v2#page=5). Their [proof of Theorem 1(a)](https://arxiv.org/pdf/2512.04940v2#page=6), specialized to the Mittag-Leffler laws, already gives the multiplier when both points are on the right boundary. Given 1, the conditional mean of $Y_2 V$ given $Y_2$ is $Y_2$, so conditional Jensen proves 3.

## Necessity and the reversed direction

First assume 3. If $\alpha_1>\alpha_2$ and $\rho_2<A_2$, take $\alpha_2<p<\alpha_1$. Then $\mathbb E Y_1^p<\infty$ and $\mathbb E Y_2^p=\infty$. To use only convex tests with finite expectations, take
$$
 \phi_N(x)=
 \begin{cases}
  0 & x\le0,\\
  x^p & 0\le x\le N,\\
  N^p+pN^{p-1}(x-N)& x>N .
 \end{cases}
$$
These functions are convex with at most linear growth. On $[0,\infty)$ they increase to $x^p$, as can be seen from the ordered tangent lines to the right of their points of contact. Hence
$\mathbb E\phi_N(Y_2)\le\mathbb E\phi_N(Y_1)\le\mathbb E Y_1^p$ contradicts monotone convergence. This proves the second part of 2.

Finally 1 forces $\rho_1\le\rho_2$. Rescale the multiplier so that $X_1\overset d=X_2W$. Let $E,F,G$ be independent exponentials of mean one, independent also of $W$. On the imaginary axis substitute (1) into $M_1=M_2\mathbb E W^s$, cancel the common $\Gamma(1+s)$, and multiply out the denominators. Since $\mathbb E E^{z}=\Gamma(1+z)$ there, we obtain the equality in distribution
$$
 W E^{-A_2}F^{-\rho_1}G^{\rho_1}
   \ \overset d=\ E^{-A_1}F^{-\rho_2}G^{\rho_2}. \tag{2}
$$
The use of the same letters on both sides indicates their laws. If $\rho_2<\rho_1$, the moment of order $-1/\rho_1$ of the right side is finite, while the left side contains the divergent factor $\mathbb E G^{-1}$ multiplied by strictly positive expectations. Tonelli applies even if $W$ has no such moment. This contradiction proves the remaining assertion. In particular, the moment comparison in (2) takes place **after** recovering an equality of probability laws. It does not evaluate a quotient of divergent Mellin integrals.

## The possible paths

Fix a requested central height $1<H<2$ at positivity $1/2$. Write the height function as $\alpha(\rho)$, $0<\rho<1$. The admissible upper boundary is
$\min(1/(1-\rho),1/\rho)$. The theorem gives an exact criterion for all ordered pairs on the graph:
$$
 \text{If }\rho<\sigma\text{ and }\alpha(\sigma)\sigma<1,
 \qquad \alpha(\rho)\le\alpha(\sigma). \tag{3}
$$
In particular a path with nonincreasing convex order is nondecreasing in height until it hits the right boundary. From a boundary point on, no later point can lie below that boundary, since its height would be less than the earlier boundary height. The criterion itself needs no continuity assumption.

A continuous example with the prescribed middle point and endpoint limits is
$$
 \alpha(\rho)=
 \begin{cases}
 1+(H-1)\rho/(1-\rho),&0<\rho\le1/2,\\
 \min(H,1/\rho),&1/2\le\rho<1 .
 \end{cases} \tag{4}
$$
It lies under the upper boundary and above one. All pairs satisfy (3), including pairs across the join. The graph tends to the requested corner points $(\alpha,\rho)=(1,0)$ and $(1,1)$. As in the source these are geometric endpoints, excluded from the comparison of normalized, nondegenerate branches.

Moreover if $H$ is required to be the greatest height, the right part of (4) is **forced**. At any $\rho>1/2$ with height strictly below $1/\rho$, comparison with the midpoint forces height at least $H$, hence exactly $H$. At a boundary point the height is $1/\rho\le H$. This proves the assertion. For any path satisfying (3), even without a prescribed maximum, the right half cannot fall immediately after the middle point because $1/\rho>H$ on $(1/2,1/H)$. Nor can the path stay strictly below the boundary throughout and have right limit one.

Simon discusses the interior of the roof without defining whether a subroof can meet the outer edges. Thus an admissible graph with the stated endpoint limits exists, but a strictly descending inner right edge is impossible. Positive multiplicative normalization offers no escape from this obstruction because convex order forces equal means.

A positive change of scale followed by a finite shift also preserves the positive moment cutoff. Indeed, $(aX+b)_+$ with $a>0$ is between $aX/2$ and $2aX$ for all sufficiently large $X$. The same tests $\phi_N$ still rule out the interior descent. If the power of $X$ is allowed to vary, a [strictly interior path](POWER-PATH.md) is possible. The [endpoint analysis](BRANCH-ENDS.md) explains why even the mean-normalized comparison cannot include an integrable law at the left corner.

## Which statements are formalized

The formal proof uses laws of logarithms. Convolution is addition of independent logarithms and thus multiplication of their exponentials. The predicate `UnitLaw` means that the measure is a probability and the exponential has mean one. The relation `Cx` tests convex functions on the exponentials whenever both integrals are finite. This suffices since every real-valued convex function on the line is continuous and has an affine minorant. With finite first moments, a test whose larger expectation is infinite imposes no further restriction.

Here is the written construction of [the frame](../../lean/BranchFrame.lean) required by the Lean theorems. For $v<1$, take the base to be the law of
$$
 -v\log E-\log\Gamma(1-v),
$$
where $E$ is exponential of mean one. This gives a unit law. Its characteristic function $\Gamma(1-ivt)\Gamma(1-v)^{-it}$ never vanishes, and its exponential moment at real $p$ is finite exactly when $pv<1$. For $0<u\le v<1$ or $v\le u<0$, take the increment to be the law of
$$
 u\log Z_{u/v}-\log\!\left(\frac{\Gamma(1-v)}{\Gamma(1-u)}\right).
$$
Use a point mass at zero for parameters outside the respective domains. Put $d=u/v$. For $x>0$ independence gives
$$
 \Pr\big((E/Z_d)^d>x\big)=\mathbb E e^{-x^{1/d} Z_d}=e^{-x}.
$$
Raising to the power $-v$ shows $E^{-v}\overset d=E^{-u}Z_d^u$. This proves the required convolution identity for both signs of the parameters. Taking expectations by Tonelli verifies the increment normalization. The two increments at $(\rho,A)$ and $(-\rho,-1)$ now give exactly the log-law of $Y$ by Proposition 7.

[BranchAnswer](../../lean/BranchAnswer.lean) proves the comparison and multiplier criteria for any such frame. [BranchPath](../../lean/BranchPath.lean) uses the reciprocal height
$$
 A(\rho)=\max\{\rho,b,1-2(1-b)\rho\},\qquad b=1/H.
$$
On the left half this is the line from $1$ to $b$, and $A(\rho)\ge1-\rho$ since $b\ge1/2$. Its reciprocal gives a second increasing left half. On the right half $A(\rho)=\max(\rho,b)$, which gives exactly the right half of (4). Lean checks admissibility, the three parameter values, the comparison and the forced right half when $H$ is maximal. At $H=2$ both paths coincide with the entire upper boundary, so the comparison extends along that boundary as well.
