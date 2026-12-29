# A transition for critical points under a quadratic change of measure

## The problem and the answer

Take the probability measure $W$ proportional to either
$(1-x^2)^a\,dx$ on $(-1,1)$, $a>-1$, or $e^{-x^2}\,dx$ on
$\mathbb R$. Write $w$ for its density. In the first case set
$\sigma=1-x^2$, $\lambda_j=j(j+2a+1)$. In the second use
$\sigma=1$, $\lambda_j=2j$. Define
$$
 {\cal L}f=(\sigma w f')'/w,\qquad d\mu_t(x)=\frac{dW(x)}{x^2+t^2},\qquad t>0.
$$
For $n\ge3$ let $P_n$ be monic orthogonal for $\mu_t$ and let
$\widehat Q_n$ be the monic solution of
${\cal L}\widehat Q_n=-\lambda_nP_n$ with zero $W$-mean.
The critical points are the same for every additive normalization,
including one specified by a complex zero.

The Jacobi case tests the [conjecture following Theorem 5.1](https://arxiv.org/pdf/1303.2479#page=10),
also stated in [§6](https://arxiv.org/pdf/1303.2479#page=13).
In the Hermite case the [preprint's Proposition 4](https://arxiv.org/pdf/1504.03297#page=6)
asserts the conclusion for precisely these quadratic denominators.
Both statements fail at arbitrarily large odd degrees, with $t$ allowed to vary. Even if the index restriction $n>2m+1$ from [the Jacobi recurrence](https://arxiv.org/pdf/1303.2479#page=5) is imposed, all odd $n\ge7$ qualify.
The following classification also shows that every fixed $t>0$ is eventually on the real side.

The fixed-degree Hermite transition already appears in the companion
[centered Hermite calculation](../differential-zeros/centered.md), whose parameter
is $t^2$ in the present notation. Here the Hermite operator and its
eigenvalues are both doubled, leaving (1) unchanged. We include that case
to give a common proof, order the thresholds by degree and determine
their scale. The Hermite correction is a single earlier result.

**Theorem.** For even $n$, all critical points are simple and in the
open support interval, and strictly interlace the zeros of $P_n$.
For each odd $n$ there is a unique $t_n>0$ with the following properties.

* For $0<t<t_n$ there is one nonzero pure imaginary conjugate pair of critical points. The other $n-3$ critical points are real, simple and in the open interval.
* At $t_n$ the pair becomes a double critical point at zero, with all other critical points still simple and interior.
* Above $t_n$ all critical points are simple, interior and strictly interlace the zeros of $P_n$.

At odd degrees the zero-mean polynomial itself has the same imaginary-pair transition, with a permanent zero at the origin. At the transition the origin is a triple zero. At even degrees $\widehat Q_n$ has its own threshold $t_n$. Its exceptional pair is purely imaginary below $t_n$, coalesces at zero at $t_n$ with multiplicity two, and is real, simple and interior above $t_n$. All remaining zeros are simple and interior in either parity. These statements about the zeros of $\widehat Q_n$ use its specified additive constant.

The thresholds satisfy $t_{n+2}<t_n$. With $\ell=1$ for odd $n$
and $\ell=2$ for even $n$, their asymptotics are
$$
 \begin{array}{ll}
 \text{Jacobi:}& t_n=\ell/n+\ell(1/2-a)/n^2+O_a(n^{-3}),\$$2mm]
 \text{Hermite:}& t_n=\ell/\sqrt{2n}+O(n^{-3/2}).
 \end{array}
$$
In particular the qualification about varying $t$ is essential.

## A monotone coefficient

Write $p_j$ for the monic classical polynomials of $W$,
$h_j=\int p_j^2\,dW$, and $B_j=h_j/h_{j-1}$ for $j\ge1$.
The recurrence $xp_j=p_{j+1}+B_jp_{j-1}$ has
$$
 B_j=\frac{j(j+2a)}{(2j+2a-1)(2j+2a+1)}
 \quad\text{or}\quad B_j=j/2
$$
respectively. For $j=1$ in Jacobi use $B_1=1/(2a+3)$, including $a=-1/2$.
These follow from the classical [recurrences and norms](https://dlmf.nist.gov/18.9)
after monic normalization. Clearing the denominator makes $P_n$
orthogonal for $W$ through degree $n-3$, and symmetry gives its parity. Thus
$$
 P_n=p_n+c_n(t)p_{n-2},\qquad
 \widehat Q_n=p_n+\frac{\lambda_n}{\lambda_{n-2}}c_n(t)p_{n-2}.                 \tag{1}
$$
Indeed ${\cal L}p_j=-\lambda_jp_j$ and $n-2\ge1$.

There is a useful variational identity
$$
 h_{n-2}c_n(t)=\int P_n^2\,d\mu_t
        =\min_{\text{real monic }\deg R=n}\int R^2\,d\mu_t.                      \tag{2}
$$
In the first integral one factor may be replaced by
$(x^2+t^2)p_{n-2}$ since the difference has smaller degree. The minimum
follows by orthogonality. The coefficient is smooth on $t>0$ by the
positive moment system and differentiation under the integral on compact
parameter intervals. It has strictly negative derivative because
$\partial_t P_n$ has degree below $n$ and
$$
 h_{n-2}c_n'(t)=-2t\int P_n^2/(x^2+t^2)^2\,dW<0.
$$
At infinity $c_n\to0$ by testing with $p_n$. At zero test with
$xp_{n-1}$ to give $c_n(t)<B_{n-1}$. The coefficients in (1)
therefore converge as $t\downarrow0$. Fatou's lemma puts the limiting
polynomial $P_*$ in $L^2(dW/x^2)$, forcing $P_*(0)=0$ since the
density is positive and continuous there. The norm of the monic
$P_*/x$ in $L^2(dW)$ is at least $\sqrt{h_{n-1}}$, so
$c_n(0+)=B_{n-1}$.

## How the pair crosses the origin

For any of these symmetric classical systems, write
$p_{2d+\epsilon}(x)=x^\epsilon g_d(x^2)$ for $\epsilon=0,1$.
Then $g_d$ is monic orthogonal for the image of $x^{2\epsilon}dW$
under squaring. For $d\ge2$ and $K>0$ the polynomial $g_d+K g_{d-1}$ has
$d-1$ simple positive roots in the interior of that image interval and
one further simple root below the smallest zero of $g_{d-1}$. Indeed
the signs at the zeros of $g_{d-1}$ alternate by interlacing, with a
sign change also on each outside interval. On the right use positivity
at 1 or at sufficiently large arguments. These sign changes exhaust
the degree. For $d=1$ write $g_1(s)=s-\xi$ with $\xi$ interior. The only root is $\xi-K<\xi$.
The leftmost root is positive, zero or negative according as $K$
is below, equal to or above $-g_d(0)/g_{d-1}(0)>0$.
Squaring back gives the stated multiplicities, including the extra simple
factor $x$ for odd parity.

The monic derivatives $p_j'/j$ are the classical polynomials of degree
$j-1$ with $a$ replaced by $a+1$ in Jacobi and unchanged in
Hermite. This follows also by integrating by parts against $\sigma W$.
For an even polynomial of degree $k$ the ratio at zero just used is
$B_{k-1}$ by the recurrence. For odd $k\ge3$ the ratio after removing
$x$ is $k B^*_{k-2}/(k-2)$, where the star means the derivative
system. Apply this test first to (1), then to
$$
 \widehat Q_n'/n=p^*_{n-1}+
    \frac{(n-2)\lambda_n}{n\lambda_{n-2}} c_n(t)p^*_{n-3}.
$$
For odd $n$ the two comparisons coincide because the coefficient of
$x$ in $\widehat Q_n$ is its derivative at zero. For even $n$
the critical-point comparison requires $c_n=B_{n-1}$ for a collision,
which is out of range by (2). In fact the collision value is
$B^{**}_{n-3}(n-1)n\lambda_{n-2}/((n-3)(n-2)\lambda_n)=B_{n-1}$
in both systems.

In the remaining comparisons, set $y_n(t)=B_{n-1}-c_n(t)$.
The unique threshold is $y_n(t_n)=\delta_n$, with
$$
\begin{array}{c|cc}
 & n\text{ odd} & n\text{ even}\\ \hline
 \text{Jacobi} &
 \dfrac{n+2a-1}{(2n+2a-3)(n+2a+1)}
 &\dfrac{2(n-1)}n\,\dfrac{n+2a-1}{(2n+2a-3)(n+2a+1)}\$$2mm]
 \text{Hermite}& 1/2 & (n-1)/n .
\end{array}                                                               \tag{3}
$$
Both $0<\delta_n<B_{n-1}$ follow directly or from the strictly
positive collision values
$n\lambda_{n-2}B^*_{n-2}/((n-2)\lambda_n)$ for odd $n$
and $\lambda_{n-2}B_{n-1}/\lambda_n$ for even $n$.
When all critical points are real and simple, insert the two ends of
the interval among the zeros of $\sigma w\widehat Q_n'$.
The function vanishes at those ends by continuity or by its limits
at infinity. Rolle's theorem gives a zero of $P_n$ in each gap,
including the unbounded ones by an interior extremum. This accounts for all $n$ zeros.

## A ratio identity

Let $F_j(z)=\int p_j(x)/(z-x)\,dW(x)$ and
$u_j(t)=i^{j+1}F_j(it)$. All $u_j$ are positive. Indeed
$p_j(it)=i^jA_j(t)$ with $A_j>0$ by the recurrence.
By orthogonality
$p_j(it)F_j(it)=\int p_j(x)^2/(it-x)\,dW(x)$;
symmetry gives $A_j u_j=t\int p_j^2\,d\mu_t$.
For $j\ge1$ put $r_j=u_j/u_{j-1}$. The recurrence and
$\int P_n(x)/(it-x)\,dW(x)=0$ (orthogonality for $\mu_t$
against $-it-x$) give
$$
 u_{j+1}=B_j u_{j-1}-t u_j,\qquad r_j=\frac{B_j}{t+r_{j+1}},\qquad
 c_n=u_n/u_{n-2},\qquad y_n=t r_{n-1}.
$$
In particular
$$
 y_{n+2}=\frac{B_n y_n}{B_{n-1}-y_n}-t^2.                                  \tag{4}
$$

## Strict ordering of the thresholds

In Jacobi put $j=n-1$. Integration by parts gives
$$
 (1+t^2)u_j'=(j+2a)t u_j-(2j+2a+1)B_j u_{j-1},\qquad
 (1+t^2)u_{j-1}'=-jt u_{j-1}-(2j+2a-1)u_j.
$$
For the first identity integrate the derivative in $x$ of
$(1-x^2)w(x)p_j(x)/(z-x)$, using
$(1-x^2)p_j'=-jx p_j+(2j+2a+1)B_jp_{j-1}$.
The latter formula follows by parity, leading coefficient and
integration by parts against $p_{j-1}$ and all lower degrees.
Equivalently $(1-z^2)F_j'=-(j+2a)zF_j+(2j+2a+1)B_j F_{j-1}$.
To get the second identity apply the first one at $j-1$ and use the recurrence.
Here $j\ge2$ and each boundary term vanishes since $a+1>0$.
For Hermite the corresponding equations are $u_j'=2t u_j-j u_{j-1}$
and $u_{j-1}'=-2u_j$, by the same integration with $p'_j=j p_{j-1}$.

Consequently, writing $y=y_n$, we have in the respective cases
$$
\begin{split}
 t(1+t^2)y' &=y+(2n+2a-3)y^2-(2n+2a-1)t^2(B_{n-1}-y),\\
 ty' &= y+2y^2-2t^2(B_{n-1}-y).
\end{split}                                                                \tag{5}
$$
The left sides are strictly positive by (2). Define $U_n$ by making
the right side zero at $y=\delta_n,\ t^2=U_n$. Thus $t_n^2<U_n$.
Define $D_n=B_n\delta_n/(B_{n-1}-\delta_n)-\delta_{n+2}$.
Using $H=n+2a$, substitution in (3) gives
$$
\begin{array}{c|cc}
 & D_n & U_{n+2}\\ \hline
 \text{Jacobi, odd}&2/((n-2)(H+3)) & 2/(n(H+3))\\
 \text{Jacobi, even}&
 \dfrac{2((3n+2)H+n-2)}{(n-2)(H-1)(n+2)(H+3)}&
 \dfrac{2}{n(H+1)}+\dfrac{4(n+1)}{n(n+2)(H+3)}\$$2mm]
 \text{Hermite, odd}&1/(n-2)&1/n\\
 \text{Hermite, even}&(3n+2)/((n-2)(n+2))&(3n+4)/(n(n+2)).
\end{array}
$$
In all cases $U_{n+2}<D_n$. In the second row their difference
$D_n-U_{n+2}$ has numerator
$2[(4n+8)H^2+(2n^2+8)H+(n-2)(6n+8)]$ over the common
positive denominator $n(n-2)(H-1)(n+2)(H+1)(H+3)$.
Evaluate (4) at $t_{n+2}$. Its fractional term is then
$\delta_{n+2}+t_{n+2}^2<\delta_{n+2}+D_n$.
This term increases strictly with $y_n$, so $y_n(t_{n+2})<\delta_n$,
proving $t_{n+2}<t_n$.

## Size of the thresholds

For Jacobi let $R(t)=(\sqrt{1+t^2}-t)/2$, the positive solution of
$R(t+R)=1/4$. For $j\ge2$, $\epsilon_j=\log(4B_j)$ has constant
sign and nonincreasing absolute value, since
$4B_j=1+(1-4a^2)/((2j+2a)^2-1)$.
If $d_j=\log(r_j/R)$ then $d_j=\epsilon_j-\theta_j d_{j+1}$
with $0<\theta_j<1$ by the mean value theorem applied to
$\log(t+R e^x)$. For each fixed $t>0$, $r_j$ is bounded above
by $(\sup B_k)/t$, and the recurrence then bounds it away from zero.
Hence the $\theta_j$ are uniformly below one for that $t$ and the
$d_j$ are bounded. Iterating gives a convergent alternating series
with nonincreasing term magnitudes. In particular
$$
 |d_j|\le|\epsilon_j|=O_a(j^{-2})
$$
with this final bound independent of $t$. Thus
$t_nR(t_n)=\delta_n(1+O_a(n^{-2}))$.
The inverse of $s=tR(t)$ is $t=2s/\sqrt{1-4s}$ on $0<s<1/4$.
Expansion of (3) now gives the Jacobi assertion, also when $a=\pm1/2$
where $d_j=0$ for every $j\ge2$.

For Hermite, the Laplace representation of $1/(it-x)$, Fubini
and the Gaussian Fourier transform yield
$$
             u_j=2^{-j}\int_0^\infty v^j e^{-tv-v^2/4}\,dv.
$$
Indeed $1/(it-x)=-i\int_0^\infty e^{-tv-ixv}\,dv$, and integrating
the monic Hermite Rodrigues formula $j$ times gives
$\int p_j(x)e^{-ixv}\,dW=(-iv/2)^j e^{-v^2/4}$.
With $j=n-1$, take the probability density proportional to
$v^{j-1}e^{-t_n v-v^2/4}$ on $v>0$. At the threshold
$E v=2\delta_n/t_n$. Integration by parts gives
$E v^2=2j-4\delta_n$ and
$(j-1)E(1/v)=t_n+(E v)/2$.
The strict second moment and reciprocal moment inequalities imply
$$
 \frac{2\delta_n^2}{j-2\delta_n}<t_n^2<
 \frac{2\delta_n^2}{j-1-2\delta_n},
$$
where the upper bound is used only for positive denominator.
This proves the second asymptotic formula.

## Exact verification

The [rational checker](transition_check.py) verifies the collision
identities, the four entries for each column of the threshold table
and the signs' numerator identities by clearing denominators in two
independent indeterminates. The domain and positivity arguments are
in the proof above. It also proves the following enclosure in the
Legendre example:
$$
 \frac{159036544329}{10^{12}} < t_7 <
 \frac{159036544330}{10^{12}} .
$$
At both rational endpoints start with $0<r_{140}<B_{140}/t$
and apply $r_j=B_j/(t+r_{j+1})$ down to $j=6$, reversing the
bounds each time. The upper bound for $t r_6$ at the first
endpoint is below $\delta_7=6/88$, and the lower bound at
the second endpoint is above it. This calculation uses no numerical
approximation to the Cauchy integral.

Run `python3 -IB transition_check.py` or `python3 -IBO transition_check.py`.
With `--bad` a deliberate alteration of the Jacobi even-degree gap must
raise an exception. The all-degree arguments in this note are written proofs.
