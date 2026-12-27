# The exact threshold in the centered Hermite case

This addresses the Hermite assertion in [Proposition 4, preprint p. 6](https://arxiv.org/pdf/1504.03297v1#page=6), independently of the conjecture following it. Use its measure \(e^{-x^2}dx/(x^2+t)\), with \(t=x_1^2>0\) and \(n=2k+\eta>2\), \(\eta\in\{0,1\}\). Set \(\beta=\eta-1/2\). Define
\[
 c(t)=(k+\beta)
 \frac{\int_0^\infty \frac{u}{1+u}\,u^{k-1}(1+u)^{-k-\beta}e^{-tu}\,du}
 {\int_0^\infty u^{k-1}(1+u)^{-k-\beta} e^{-tu}\,du},
 \qquad c_* = \frac{n-2}{n}(k+\beta).
\]
There is exactly one \(t_n>0\) with \(c(t_n)=c_*\).

* For \(t>t_n\), both distinguished polynomial and derivative have only simple real zeros and the derivative strictly interlaces \(P_n\).
* For \(0<t<t_n\), the distinguished polynomial has one purely imaginary conjugate pair, and all other zeros are real and simple. The derivative has one such pair for odd \(n\), and all its zeros are real and simple for even \(n\).
* At equality the distinguished polynomial has a zero of multiplicity \(2+\eta\) at zero and all its other zeros are simple and real. The derivative has multiplicity \(1+\eta\) at zero and all its other zeros are simple and real.

In the even case the derivative strictly interlaces \(P_n\) for every \(t>0\). In the odd case strict interlacing fails for \(t\le t_n\).

## Proof

Use monic classical Hermite polynomials \(H_j\) for \(e^{-x^2}\) and monic Laguerre polynomials \(p_j^{(b)}\) for \(y^b e^{-y}\). Substitution \(y=x^2\) in the orthogonality integrals gives
\(H_{2j+\eta}(x)=x^\eta p_j^{(\beta)}(x^2)\).
Parity and orthogonality with the denominator cleared give
\[
 P_n=H_n+cH_{n-2},\quad
 \widehat Q_n=H_n+\frac{n}{n-2}cH_{n-2},\quad
 \widehat Q'_n/n=H_{n-1}+cH_{n-3}.
\]
Here the second identity follows from the differential eigenvalues and the last from \(H_j'=jH_{j-1}\), or directly by integration by parts.

Orthogonality of \(P_n\) against \(x^\eta\) gives \(c=-I_k/I_{k-1}\), where
\[
 I_j=\int_0^\infty p_j^{(\beta)}(y)\frac{y^\beta e^{-y}}{y+t}\,dy
 =(-1)^j\Gamma(j+\beta+1)\int_0^\infty
 \frac{u^j e^{-tu}}{(1+u)^{j+\beta+1}}\,du.
\]
Indeed use \(1/(y+t)=\int_0^\infty e^{-u(y+t)}\,du\) and the monic Rodrigues formula
\(p_j^{(\beta)}(y)y^\beta e^{-y}=(-1)^j(d/dy)^j(y^{j+\beta}e^{-y})\).
Fubini holds absolutely before integration by parts and each boundary term vanishes since \(\beta>-1\). Taking the ratio gives the displayed \(c(t)\).

The ratio divided by \(k+\beta\) is the expectation of the strictly increasing function \(u/(1+u)\) under the normalized denominator density. Its derivative is minus the covariance of that function with \(u\), strictly negative by taking two independent samples. Differentiation is justified by the exponential tail locally in \(t>0\). The expectation tends to zero as \(t\to\infty\) by scaling \(v=tu\) and dominated convergence. At \(t\downarrow0\), for \(\beta=-1/2\) the denominator diverges while the mass on each bounded interval stays bounded, so the expectation tends to one. For \(\beta=1/2\), substitution \(z=u/(1+u)\) gives a limiting beta density proportional to \(z^{k-1}(1-z)^{\beta-1}\), of mean \(k/(k+\beta)\). Thus \(c(0+)=k-1/2\) in the even case and \(k\) in the odd case. Both exceed \(c_*\), proving the threshold assertion.

For \(j\ge1\) and \(b>-1\), the polynomial \(p_j^{(b)}+A p_{j-1}^{(b)}\) has at least \(j-1\) positive sign changes by orthogonality and all roots real and simple by degree. By Rodrigues its value at zero is
\[
 (-1)^j\frac{\Gamma(j+b)}{\Gamma(b+1)}(j+b-A).
\]
Consequently its smallest root is positive, zero, or negative according as \(A<j+b\), \(A=j+b\), or \(A>j+b\). For \(\widehat Q_n\) this gives the stated threshold directly. For the derivative, when \(n=2k\) the comparison is \(c(t)<(k-1)+1/2=k-1/2\), always true. When \(n=2k+1\) it is \(c(t)<k-1/2=c_*\). Taking the square roots and accounting for parity gives every multiplicity claimed.

Finally, when the derivative has \(n-1\) simple real zeros, \(e^{-x^2}\widehat Q'_n\) has those zeros and vanishes at both infinities. Rolle's theorem between consecutive zeros and an extremum on each exterior tail supply \(n\) distinct zeros of its derivative, proportional to \(e^{-x^2}P_n\). These exhaust the zeros of \(P_n\), proving strict interlacing. Otherwise strict interlacing is impossible.

## A quintic in the range of equation (25)

The parameter \(x_1=1/4\) used in the cubic also gives a counterexample with \(k>1\). Take \(t=1/16\), \(n=5\), and
\[
 N_{2j}=\frac{1}{\sqrt\pi}\int_{\mathbb R}
 \frac{x^{2j}e^{-x^2}}{x^2+t}\,dx,\qquad M=N_0.
\]
The bound \(e^{-x^2}\le1/(1+x^2)\) and partial fractions give
\[
 M<\frac{\sqrt\pi}{\sqrt t(1+\sqrt t)}<\frac{32}{5}.
\]
Division by \(x^2+t\) gives \(N_2=1-tM\), \(N_4=1/2-t+t^2M\), \(N_6=3/4-t/2+t^2-t^3M\). Define
\[
 J_1=N_4-\frac32N_2,\qquad J_2=N_6-5N_4+\frac{15}{4}N_2 .
\]
Integrating \(xP_5=x(H_5+c H_3)\) against the modified measure shows \(J_2+cJ_1=0\). But \(J_1<-7/16\), while
\[
 J_2+\tfrac32J_1=\tfrac12+3t+t^2-t(t^2+\tfrac72t+\tfrac32)M
 >\frac3{1280}.
\]
Thus \(c>3/2=c_*\). In particular
\[
 \widehat Q_5=x^5+\left(-5+\frac53c\right)x^3+
 \left(\frac{15}4-\frac52c\right)x.
\]
The coefficient of \(x\) is negative. As quadratics in \(x^2\), both \(\widehat Q_5/x\) and \(\widehat Q'_5\) have positive leading coefficient and negative constant term. Each therefore has one positive and one negative root in that variable, giving three simple real zeros for the quintic and two for the derivative.
