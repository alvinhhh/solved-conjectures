# A partial swap of two qutrits need not maximize mutual information at half mixing

Lin Zhang, Jiamei Wang and Zhihua Chen, [Spectral density of mixtures of random density matrices for qubits](https://arxiv.org/pdf/1708.02487v2#page=8), p. 8, conjecture immediately before Proposition 3.5, ask whether every fixed pair of density matrices has its maximum output mutual information at $t=1/2$. We give a counterexample in dimension three. This treats their fixed input function $g_d$. Maximization over the input states would be a different question.

## An exact witness

Write $A=M+D,\ B=M-D$ with
$$
 M=\frac16\operatorname{diag}(1,2,3),\qquad
 D=\frac1{48}\begin{pmatrix}
 -2&2i&i\\
 -2i&2&2i\\
 -i&-2i&0
 \end{pmatrix}.
$$
Both inputs are Hermitian of trace one. After multiplication by 48 their respective diagonals are $(6,18,24)$ and $(10,14,24)$, and the sums of the absolute values of the off-diagonal entries in each row are $3,4,3$. Strict diagonal dominance gives positive definiteness.

We use natural logarithms and $S(X)=-\operatorname{tr}X\log X$. Converting to bits divides by $\log 2>0$. Put $u=2t-1$. By equations (3.5) and (3.6) in the source the two marginals are
$$
 X_\pm(u)=M\pm\big(uD+\sqrt{1-u^2}\,K\big),\qquad
 K=-i[D,M]=k\begin{pmatrix}0&1&1\\1&0&1\\1&1&0\end{pmatrix},
 \qquad k=\frac1{144}.
$$
Indeed $[A,B]=2[D,M]$ and $2\sqrt{t(1-t)}=\sqrt{1-u^2}$. The target in nats is
$$
 F(u)=S(X_+(u))+S(X_-(u))-S(A)-S(B).
$$
At zero both marginals are strictly positive by diagonal dominance. The trace derivative formula and $X_\pm'(0)=\pm D$ give
$$
 F'(0)=\operatorname{tr}D\big(\log(M-K)-\log(M+K)\big).
$$
Here the trace derivative follows by differentiating the convergent power series for $x\log x$ on a compact positive spectral interval and cycling factors inside the trace.

Set $m_j=M_{jj}$, $x_j=s+m_j$ and $\Delta_\pm(s)=\det(sI+M\pm K)$ for $s\ge0$. Direct expansion gives
$$
 \Delta_\pm=x_1x_2x_3-k^2(x_1+x_2+x_3)\pm 2k^3>0.
$$
The positivity follows from $M\pm K>0$. The inverse matrices are real symmetric, so the imaginary skew-symmetric part of $D$ contributes zero in their trace pairing. Using the first two diagonal cofactors and $d=1/24$, we obtain
$$
 \operatorname{tr}\big(D(sI+M\pm K)^{-1}\big)
 =d\frac{(x_1x_3-k^2)-(x_2x_3-k^2)}{\Delta_\pm}
 =-d(m_2-m_1)\frac{x_3}{\Delta_\pm}.
$$
The scalar identity $\log x=\int_0^\infty((1+s)^{-1}-(x+s)^{-1})\,ds$ extends to positive matrices by diagonalization. Subtracting the two logarithms yields
$$
 F'(0)=4dk^3(m_2-m_1)\int_0^\infty
 \frac{s+m_3}{\Delta_+(s)\Delta_-(s)}\,ds>0.
$$
The integrand is continuous, strictly positive and $O(s^{-5})$ at infinity. Thus $g_3(t)>g_3(1/2)$ for all $t>1/2$ sufficiently close to the midpoint. This disproves the conjecture.

## The midpoint generically fails in every dimension at least three

For $n\ge3$, pad the two inputs with a zero block and mix each with the same fraction $\varepsilon\in(0,1)$ of $I_n/n$. These new inputs are positive definite. The two midpoint marginals have first blocks
$$
 (1-\varepsilon)M+\varepsilon I_3/n\ \pm\ (1-\varepsilon)^2 K.
$$
The first blocks of their derivatives are $\pm(1-\varepsilon)D$, and the complementary derivative blocks are zero. Consequently the entropy derivative converges to the strictly positive value above as $\varepsilon\downarrow0$. This gives a faithful witness in each dimension.

In fact, in each such dimension the derivative at the midpoint is nonzero for almost every pair of faithful states, with Lebesgue measure on the affine space of trace-one Hermitian pairs. The domain is open and convex in that space. At any of its points, the two midpoint marginals are positive definite because a unitary conjugation and a partial trace preserve strict positivity of the joint product. The midpoint derivative is real analytic in the inputs by the displayed trace formula, since the marginal entries are polynomials and the matrix logarithm has a locally convergent power series about a suitable positive scalar multiple of the identity. On every ray from the faithful witness, its restriction is a real analytic function nonzero at the starting point, hence its zeros are isolated. Polar integration shows that the zero set has measure zero. A midpoint maximum would require a zero derivative.

## A finite check at a specified rational parameter

The accompanying standard-library Python verifier independently checks a strict comparison using the entropy series, without differentiating. For $q=2^{21}$, let
$$
 u=\frac{2q}{q^2+1},\qquad \sqrt{1-u^2}=\frac{q^2-1}{q^2+1},\qquad
 t=\frac{4398050705409}{8796093022210}.
$$
For each marginal at this parameter and at the midpoint, $Y=3X-I$ is traceless and Hermitian with every absolute row sum at most $r=3/5$, as checked using rational arithmetic. Thus the eigenvalues lie in $[-r,r]$, and expanding $(1+x)\log(1+x)$ gives
$$
 S(X)-\log 3=-\frac13\sum_{n=2}^{80}
 \frac{(-1)^n\operatorname{tr}(Y^n)}{n(n-1)}+R,\qquad
 |R|\le\frac{r^{81}}{80\cdot81(1-r)}.
$$
The verifier also computes both marginals directly by conjugating the product by the partial swap and tracing out each subsystem. It clears denominators by $C=144(q^2+1)Y$, taking $q=0$ and the positive square root for the midpoint. Cayley–Hamilton gives $C^3=\operatorname{tr}(C^2)C/2+\det(C)I$. This computes all traces exactly. Summing the four error bounds and rounding outwards gives
$$
 334296\cdot10^{-18}<F(u)-F(0)<334297\cdot10^{-18}\quad\text{nats}.
$$
The sign proof above is independent of this numerical certificate.
