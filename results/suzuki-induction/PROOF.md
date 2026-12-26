# A counterexample to Suzuki's complex induction statement (H)

## The question

In [*The weighted Böttcher–Wenzel inequality: cases of equality and a Ky Fan norm form*, arXiv:2611.28196v3, Remarks 1.7–1.8, pp. 5–6](https://arxiv.org/pdf/2611.28196v3#page=5), Tomoharu Suzuki asks whether [statement (H) holds over the complex numbers](https://arxiv.org/html/2611.28196v3#S1.Thmtheorem8). Write
$$
 D=\operatorname{diag}(d,1,\ldots,1),\qquad d>1,\qquad
 T(X,Y)=XDY-YDX,
$$
$$
 G(X,Y)=\|X\|_F^2\|Y\|_F^2-|\operatorname{tr}(X^*Y)|^2,\qquad
 R(X,Y)=\frac{\|T(X,Y)\|_F^2}{G(X,Y)} .
$$
The domain $G>0$ is open in the real vector space of pairs of complex matrices. The support of a pair is the sum of the ranges of $X,Y,X^*,Y^*$. Statement (H) asks whether every full-support critical pair admits a direction
$$
  (\dot X,\dot Y)=(AX+XA,\,AY+YA),\qquad A=A^*,\quad AD=DA,
$$
along which $R$ increases to second order.

## Result

**No.** In dimension three, for every $d>1$, a counterexample is
$$
 X=E_{23},\qquad Y=E_{31}+E_{12}.
$$
Here $E_{ij}=e_i e_j^*$ denotes a matrix unit. The ratio has value $1$ and the pair generates the full matrix algebra. Every permitted affine variation has ratio at most $1$ wherever defined, and its second derivative at zero vanishes. There are unrestricted directions of both strict increase and strict decrease. One can even take both matrices to be real orthogonal by using the equivalent pair $(X+Y,X-Y)$.

This is a negative answer to the induction question in Remark 1.8. Suzuki's weighted norm inequality remains valid. His Conjecture 5.1 concerns a separate bound with two Ky Fan norms.

## Proof

### 1. Full support and unrestricted criticality

The ranges of $X$ and $Y$ already span $\mathbb C^3$. Moreover $Y^2=E_{32}$, $XY=E_{21}$ and $YX=E_{13}$. Together with $X=E_{23}$ these give all matrix units by multiplication, so the pair has no nonzero proper common invariant subspace.

The matrices are Frobenius orthogonal, with squared norms $1$ and $2$. We have
$$
 T(X,Y)=E_{21}-E_{13},\qquad \|T(X,Y)\|_F^2=G(X,Y)=2 .
$$
Take arbitrary $U,V\in M_3(\mathbb C)$ and vary the pair by $(tU,tV)$ for real $t$. Then
$$
 \dot T=UDY+XDV-VDX-YDU,\qquad
 \dot T_{21}=U_{23}+V_{31},\qquad
 \dot T_{13}=-V_{12}-U_{23}.
$$
Consequently
$$
 \frac{d}{dt}\bigg|_{0}\|T(X+tU,Y+tV)\|_F^2
 =2\operatorname{Re}(2U_{23}+V_{31}+V_{12})
 =\frac{d}{dt}\bigg|_{0}G(X+tU,Y+tV).
$$
For the last equality, the squared inner-product term of $G$ has zero derivative by orthogonality. The quotient rule now gives $\dot R=0$ for all complex perturbations.

### 2. Every allowed line stays at or below the critical value

Use the splitting $\mathbb C e_1\oplus K$ with $K=\operatorname{span}\{e_2,e_3\}$. The following bound holds on an entire linear space of pairs. If
$$
 X'=\begin{pmatrix}0&0\\0&B\end{pmatrix},\qquad
 Y'=\begin{pmatrix}0&v^*\\u&0\end{pmatrix},
$$
then $X'D=DX'=X'$ and $\operatorname{tr}((X')^*Y')=0$. Thus
$$
 T(X',Y')=\begin{pmatrix}0&-v^*B\\Bu&0\end{pmatrix},\qquad
 R(X',Y')=
 \frac{\|Bu\|_2^2+\|v^*B\|_2^2}
      {\|B\|_F^2(\|u\|_2^2+\|v\|_2^2)}\le 1 .
$$
The inequality follows by Cauchy–Schwarz on the rows and columns of $B$.

Because $d>1$, every matrix commuting with $D$ is block diagonal in this splitting. In particular, for each allowed Hermitian $A$, the whole line
$$
 X_t=X+t(AX+XA),\qquad Y_t=Y+t(AY+YA)
$$
has the displayed block form. Its denominator is positive near zero by continuity. The bound $R(X_t,Y_t)\le R(X,Y)=1$ rules out a strictly increasing second variation, even if $A$ has nonreal entries.

### 3. Exact order of contact

The second variation is in fact always zero. Write
$$
 A=\alpha\oplus\begin{pmatrix}\beta&z\\\bar z&\gamma\end{pmatrix},
 \quad \alpha,\beta,\gamma\in\mathbb R,\quad z\in\mathbb C,\qquad
 k=1+t(\beta+\gamma),\quad m=1+t(\alpha+\gamma),\quad \ell=1+t(\alpha+\beta).
$$
In the preceding formula for the ratio the line gives
$$
 B=\begin{pmatrix}t\bar z&k\\0&t\bar z\end{pmatrix},\qquad
 u=\binom{tz}{m},\qquad v^*=(\ell,tz).
$$
By completing $u$ and $v$ to orthogonal pairs of equal lengths in $\mathbb C^2$,
$$
 \begin{aligned}
 G(X_t,Y_t)-\|T(X_t,Y_t)\|_F^2
 &=\left\|B\binom{m}{-t\bar z}\right\|_2^2+
   \left\|(-t\bar z,\ell)B\right\|_2^2\\
 &=t^4 |z|^2\big((\alpha-\beta)^2+(\alpha-\gamma)^2+2|z|^2\big).
 \end{aligned}
$$
For $z=0$ the ratio is constant wherever defined. For $z\ne0$ the loss is strictly quartic at zero. At a critical point the second derivative on a smooth curve depends only on its velocity, so a different parametrization cannot produce a positive second variation in these directions.

### 4. The restriction on directions is essential

Direct multiplication gives
$$
 R(X+tE_{11},Y)=\frac{1+d^2t^2}{1+t^2},\qquad
 R(X+tE_{32},Y)=\frac{1}{1+t^2}.
$$
Indeed $T(E_{11},Y)=d(E_{12}-E_{31})$ is orthogonal to $T(X,Y)$ and $T(E_{32},Y)=0$. These are genuine ascent and descent directions for the unrestricted problem.

Finally, an invertible change of basis of the ordered pair multiplies $T$ by the determinant and $G$ by its squared modulus. It therefore preserves $R$, criticality and the support. It commutes with the prescribed simultaneous variation, by linearity. Taking $(X+Y,X-Y)$ gives two signed permutation matrices, both real orthogonal, exhibiting the same obstruction. $\square$

## Further structure of the counterexample

There is also a degenerate obstruction in every dimension $n\ge2$. The independent pair $(I,D)$ has full support and zero numerator, hence is critical. Its permitted perturbations are $(I+2tA,D(I+2tA))$, whose weighted commutator remains zero. The preceding three-dimensional example has positive value and no nonzero proper common invariant subspace.

The following proposition classifies the **positive** obstructions within the block family of Section 2.

**Proposition.** Let $K=\mathbb C^{n-1}$, $X=0\oplus B$ and $Y=\left(\begin{smallmatrix}0&v^*\\u&0\end{smallmatrix}\right)$. Suppose $R>0$ and $(X,Y)$ is critical in the full matrix space. Then either

1. $R=1$ and, after scaling $B$, there are orthogonal unit vectors $p,q\in K$ with $B=pq^*$, $u\in\mathbb Cq$ and $v\in\mathbb Cp$, or
2. $R=1/2$ and some direction allowed by (H) gives a strictly positive second variation.

Every pair in the first case with $(u,v)\ne(0,0)$ is critical and has no such direction. Its support has dimension three.

**Proof.** For fixed $u,v$, the restriction of $R$ to variations in $B$ is the Rayleigh quotient on matrices of the self-adjoint map
$$
 B\longmapsto \frac{vv^*B+Buu^*}{\|u\|^2+\|v\|^2}.
$$
For fixed $B$, it is the Rayleigh quotient in $(u,v)$ of $\operatorname{diag}(B^*B,BB^*)/\|B\|_F^2$. A stationary vector for a Hermitian Rayleigh quotient is an eigenvector, as follows by differentiating in arbitrary directions. Thus with $\lambda=R$,
$$
 vv^*B+Buu^*=\lambda(\|u\|^2+\|v\|^2)B,\qquad
 B^*Bu=\lambda\|B\|_F^2 u,\qquad BB^*v=\lambda\|B\|_F^2 v .
$$

If $\lambda=1$, at least one of $u,v$ is nonzero. The last two equations show that the top singular value of $B$ equals $\|B\|_F$. Hence $B$ has rank one. Each nonzero $u$ or $v$ lies on its right or left singular line, respectively. Normalize $B=pq^*$, so $u=a q$ and $v=b p$. The remaining test for full criticality is the perturbation $X\mapsto X+t\eta E_{11}$. In fact variations in the off-diagonal blocks of $X$ and the diagonal blocks of $Y$ give a block diagonal first variation of $T$, orthogonal to $T$, and zero first variation of $G$. All variations within the family are stationary at its maximum. For the remaining test $\dot G=0$ and
$$
 \operatorname{tr}(T^*\dot T)=-d\eta(|a|^2+|b|^2)p^*q .
$$
This vanishes in real part for every complex $\eta$ exactly when $p\perp q$. Conversely that condition proves full criticality. Section 2 gives the obstruction, and the support is $\mathbb C e_1\oplus\operatorname{span}\{p,q\}$.

Now suppose $0<\lambda<1$. Both $u$ and $v$ are nonzero, since otherwise the first Rayleigh operator is a projection. Put $p=v/\|v\|$ and $q=u/\|u\|$. Split $B$ using the row and column subspaces specified by the projections $pp^*$ on the left and $qq^*$ on the right. The first operator acts as the identity on the $pp^*Bqq^*$ component and as zero on the $(I-pp^*)B(I-qq^*)$ component, so both vanish. The blocks $pp^*B(I-qq^*)$ and $(I-pp^*)Bqq^*$ are nonzero because $B^*p\ne0$ and $Bq\ne0$ by the last two equations. They have respective eigenvalues $\|v\|^2/(\|u\|^2+\|v\|^2)$ and $\|u\|^2/(\|u\|^2+\|v\|^2)$. Hence $\lambda=1/2$ and $\|u\|=\|v\|$. The last two equations give $\|Bq\|=\|B^*p\|=\|B\|_F/\sqrt2$. Rescaling the pair separately by positive constants therefore gives
$$
 u=q,\qquad v=p,\qquad B=p r^*+s q^*,\qquad
 \|s\|=\|r\|=1,\quad p\perp s,\quad r\perp q .
$$

For a Hermitian $H$ on $K$ put $C_t=1\oplus(I+tH/2)$ and consider $(C_t X C_t^*,C_t Y C_t^*)$. This curve has the allowed initial velocity for $A=0\oplus(H/2)$. Its effect is to replace each $w\in\{p,q,r,s\}$ by $w_t=(I+tH/2)w$. Put $P=\|p_t\|^2$, $Q=\|q_t\|^2$, $L=\|r_t\|^2$, $S=\|s_t\|^2$, $W=p_t^*s_t$ and $V=r_t^*q_t$. Write $N_t,G_t$ for the numerator and denominator along the curve. From
$$
 B_tq_t=V p_t+Q s_t,\qquad B_t^*p_t=P r_t+\bar W q_t,\qquad
 \|B_t\|_F^2=PL+SQ+2\operatorname{Re}(W\bar V),
$$
we obtain
$$
 N_t-\tfrac12G_t=
 \tfrac12(Q-P)(SQ-LP)+P|V|^2+Q|W|^2+(P+Q)\operatorname{Re}(W\bar V).
$$
Writing $h_w=w^*Hw$, the coefficient of $t^2$ is
$$
 \tfrac12(h_q-h_p)(h_s+h_q-h_r-h_p)+|p^*Hs+r^*Hq|^2 .
$$
When $pp^*\ne qq^*$, take $H=qq^*-pp^*$. Then $h_q-h_p=2(1-|p^*q|^2)>0$ and $h_s-h_r=|q^*s|^2+|p^*r|^2\ge0$. Otherwise the first term vanishes and the complex linear functional $H\mapsto\operatorname{tr}((sp^*+qr^*)H)$ is nonzero, since $s\perp q$ and $s^*(sp^*+qr^*)p=1$. It cannot vanish on all Hermitian matrices, which span the complex matrix space over $\mathbb C$. In either case some allowed $H$ makes the coefficient positive. Since $G_0>0$ and the pair is critical, this yields strictly positive second variation on the affine line of the same velocity. $\square$


### Why the last step needs complex directions

The value-one example in Section 1 works over both fields. The classification just proved uses the complex field. For example, take
$$
 X=E_{23}-E_{32},\qquad Y=E_{12}+E_{21}.
$$
Here $p=q=e_2$, $r=e_3$, $s=-e_3$ and $R=1/2$. The two Rayleigh equations hold, and the top-left variation pairs with zero because $p^*Bq=0$. Thus this too is a full-support critical point. Put $J=\left(\begin{smallmatrix}0&1\\-1&0\end{smallmatrix}\right)$. For a real symmetric generator $\alpha\oplus C$, the identity $CJ+JC=(\operatorname{tr} C)J$ shows that $B_t$ is a multiple of $J$, while $u_t=v_t$. This gives $R=1/2$ everywhere the affine line is defined. For the complex Hermitian generator $0\oplus iJ/2$, direct multiplication gives
$$
 R(t)=\tfrac12+\frac{4t^2}{4+5t^2+t^4},
$$
whose second derivative at zero is $2$.

## Scope and verification

Suzuki describes a real four-dimensional obstruction of value $2/(3-d)$ for $1<d<2$ in [Remark 1.8](https://arxiv.org/pdf/2611.28196v3#page=6). The present value-one example answers the question as stated. It leaves open, for example, whether the conclusion of (H) holds at positive critical values above one in dimensions at least three. The author mentions work in preparation. No priority claim is intended.

The Lean declaration `SuzukiMatrix.counterexample` covers full support, positivity, value one, unrestricted stationarity and failure of (H) for every real $d>1$. It proves the stronger support fact that the ranges of $X,Y$ alone span the space. The accompanying lemmas give the exact quartic identity and the vanishing ordinary real second derivative along all allowed affine lines. The change of basis, algebra generation, unrestricted saddle directions, classification in the block family and real-field comparison are written arguments.

Run `python3 -IB verify.py` for symbolic checks over the Gaussian integers. The unrestricted first variation uses 36 real coordinate variables. The allowed variations use five real coordinates, symbolic $d$ and symbolic $t$. The program also checks the two scalar expansions in the block classification.
