# Sharp zero counts for differential orthogonality with Laguerre and Hermite weights

## Question and answer

J. Borrego-Morell and H. Pijeira-Cabrera, [*Differential orthogonality: Laguerre and Hermite cases with applications*](https://doi.org/10.1016/j.jat.2015.03.005), Journal of Approximation Theory **196** (2015), 111–130. The unnumbered conjecture follows the proof of Proposition 4 on [p. 6 of arXiv:1504.03297v1](https://arxiv.org/pdf/1504.03297v1#page=6). The definitions are on [preprint pp. 1–3, equations (1)–(11)](https://arxiv.org/pdf/1504.03297v1#page=2).

For each integer \(n>m\), let \(P_n\) be monic orthogonal for the finite positive measure \(d\mu=w(x)\,dx/\rho(x)\), where \(\rho\) is a polynomial of degree exactly \(m\). The two cases are

* Laguerre on \((0,\infty)\), with \(w=x^\alpha e^{-x}\), \(\alpha>-1\), and \(\sigma=x\).
* Hermite on \(\mathbb R\), with \(w=e^{-x^2}\) and \(\sigma=1/2\).

Write \(Lf=(\sigma w f')'/w\). The distinguished monic solution \(\widehat Q_n\) in (9) satisfies
\[
 L\widehat Q_n=-nP_n,\qquad \int \widehat Q_n w=0.
\]
Every solution \(Q_n\) in (11) differs by a constant. The authors conjecture for **every** such measure, Laguerre \(m>1\) or Hermite even \(m>2\), that both \(\widehat Q_n\) and \(\widehat Q'_n\) have only simple real zeros and that the critical points of \(Q_n\) interlace the zeros of \(P_n\).

**Both branches are false, including the critical-point claim.** In fact, let \(d=\lfloor m/2\rfloor\). For each fixed admissible \(m,n\) and each fixed Laguerre parameter, the sharp minimum numbers of distinct real zeros on the whole line are
\[
 \boxed{n-2d\quad\text{for }\widehat Q_n,\qquad n-1-2d\quad\text{for }\widehat Q'_n.}
\]
The minima occur simultaneously, with simple real zeros and denominators strictly positive on the support. More generally for each \(0\le r\le d\) one can realize exactly \(r\) conjugate pairs counted with multiplicity in **each** polynomial simultaneously. For \(r>0\), strict interlacing with the \(n\) simple real zeros of \(P_n\) is impossible. The measure is allowed to depend on \(n\). This is a finite-degree result.

Equation (24) and Proposition 3 of the source give the sign-change lower bounds. Parity sharpens them on the whole line when the denominator has odd degree. The point here is to attain both bounds simultaneously with the coefficients constrained by the measure and equation (9).

There is also a problem with the centered Hermite case of Proposition 4 itself. See the cubic below and the separate proof of the exact transition for all degrees in [centered.md](centered.md).

## Proof of the sharp bounds

Let \(p_j\) be the monic classical polynomials for \(w\). They satisfy \(Lp_j=-jp_j\), as follows also by symmetry of \(L\) on polynomials and its triangular action. Since \(\int P_n x^j w=\int P_n x^j\rho\,d\mu=0\) for \(j<n-m\), its classical expansion starts at degree at least \(n-m\ge1\). Multiplying each coefficient of \(p_j\) by \(n/j\) gives \(\widehat Q_n\), justifying the normalization and its continuous dependence on \(P_n\). It too is orthogonal to all polynomials of degree less than \(n-m\) for \(w\). Thus it has at least \(n-m\) sign changes in the open interval of orthogonality. Otherwise multiplying by the simple factors at its sign changes would violate orthogonality. The number of odd-multiplicity real roots on the whole line has the parity of \(n\), so it is at least \(n-2d\). Rolle's theorem gives the derivative bound.

### Concentrating the measure

Fix \(1\le r\le d\). Put \(k=n-r>r\), and list the zeros of \(p_k\) as \(a_1<\cdots<a_k\). They are simple and interior by the same sign-change argument. Define
\[
 D(x)=\prod_{i=1}^r(x-a_i),\qquad
 \rho_\varepsilon=D^2+\varepsilon^2,\qquad \varepsilon>0.
\]
First work with denominator degree \(2r\). We claim the corresponding \(P_{n,\varepsilon}\) converges coefficientwise to \(P_*=D p_k\) as \(\varepsilon\downarrow0\).

Indeed the monic orthogonal polynomial minimizes the squared norm over monic polynomials of its degree by Pythagoras. The competitor \(D p_k\) bounds this minimum by \(\int p_k^2 w\). For \(0<\varepsilon\le1\) this also bounds the squared norm for \(w/(D^2+1)\), hence all coefficients by finite dimensionality. For any convergent subsequence with limit \(P_*\), Fatou's lemma gives
\[
 \int (P_*/D)^2 w\le\int p_k^2 w.
\]
Each root of \(D\) is interior with positive continuous weight, so a pole would make the integral infinite. Hence \(D\mid P_*\), and uniqueness of the monic minimizer for \(w\) forces \(P_*/D=p_k\). All subsequential limits agree.

### Counting critical points

Write \(Q_*\) for the coefficientwise limit of the distinguished polynomials. It has at least \(s=k-r=n-2r\) sign changes in the open support by the expansion argument at degree \(2r\), since orthogonality passes to the limit. Set
\[
 F=\sigma w Q_*',\qquad
 F'=-n w D p_k=-n w D^2\prod_{i=r+1}^k(x-a_i).
\]
At both ends of the support \(F\) tends to zero. Up through \(a_{r+1}\), the derivative has fixed sign apart from isolated zeros. Hence \(F\) has no zero there in the open support. Beyond \(a_{r+1}\) there are just \(s-1\) simple zeros of \(F'\). If \(F\) has \(N>0\) zeros there counting multiplicities, Rolle's theorem gives at least \(N-1\) zeros of \(F'\) counting multiplicities up to the last zero, and at least one more afterwards because \(F\) returns to zero at infinity and is nonzero on that tail. Thus \(N\le s-1\).

For Laguerre no additional derivative zeros occur on \(( -\infty,0]\). At zero the equation gives \((\alpha+1)Q_*'(0)=-nP_*(0)\ne0\). For \(x<0\), the polynomial differential equation implies
\[
 x|x|^\alpha e^{-x}Q_*'(x)=-n\int_0^x |u|^\alpha e^{-u}P_*(u)\,du\ne0
\]
because all roots of \(P_*\) are positive.

Thus \(Q_*'\) has at most \(s-1\) real roots counted with multiplicity. The \(s\) sign changes of \(Q_*\) and Rolle's theorem force equality, with all these derivative roots simple. The same multiplicity form of Rolle's theorem forces exactly \(s\) simple real roots of \(Q_*\). These counts persist for all sufficiently small positive \(\varepsilon\). Indeed simple real roots stay real under small real coefficient changes, and neighborhoods of the remaining roots can be chosen disjoint from the real axis. Both leading coefficients are fixed.

### Restoring the prescribed degree

For \(r=0\) start with \(\rho=1\) and the classical polynomials. For \(r\ge1\) fix one of the small positive parameters just obtained. Multiply the denominator by \((1+\delta x)^{m-2r}\) for Laguerre or \((1+\delta x^2)^{(m-2r)/2}\) for Hermite. These factors are at least one on the support. As \(\delta\downarrow0\), all moments converge by domination, so the positive definite moment equations give coefficient convergence of \(P_n\), and hence of \(\widehat Q_n\) and its derivative. For sufficiently small positive \(\delta\) their real-root counts persist and the degree of the denominator is exactly \(m\). This proves the result.

## A separate counterexample to Proposition 4

Take the paper's centered Hermite measure with \(x_1=1/4\) and \(n=3\). By parity,
\[
 P_3=x^3-a x,\qquad
 a=\frac{\int_{\mathbb R} x^4 e^{-x^2}/(x^2+x_1^2)\,dx}
         {\int_{\mathbb R} x^2 e^{-x^2}/(x^2+x_1^2)\,dx}.
\]
The numerator is below \(\sqrt\pi/2\). The denominator exceeds \(\sqrt\pi-\pi x_1>\sqrt\pi/2\), using \(\int_{\mathbb R}dx/(x^2+x_1^2)=\pi/x_1\) and \(\pi<4\). Thus \(0<a<1\). Direct substitution and zero Gaussian mean give
\[
 \widehat Q_3=x^3+3(1-a)x,\qquad \widehat Q_3'=3x^2+3(1-a)>0.
\]
There is just one real zero and no real critical point. The inference following (25) overlooks that a real zero in the variable \(x^2\) can be negative. The [all-degree calculation](centered.md) also contains a quintic counterexample for the same denominator, within the proof's range \(k>1\).

See [certificates.md](certificates.md) for explicit strictly positive rational denominators in the two conjectured ranges, and [references](references.md) for related results.
