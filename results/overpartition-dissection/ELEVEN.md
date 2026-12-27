# An elementary 9-dissection at 11

For $f_d=\prod_{j\ge1}(1-q^{dj})$, write $F=f_1f_2$, $G=F(q^{11})$, and
$S(H)=\sum_{n\ge0}[q^{9n+8}]H\,q^n$. We prove in $\mathbb F_3[[q]]$ that
$$
 S(F/G)=-q^2G^2=2q^2 F(q^{33})/G,
 \qquad S(FG^8)=2q^2 F(q^{33}).
$$
Indeed $G^9=G(q^9)$ makes these equivalent. By Alanazi–Saikia (1.2),
$\sum B_{11,3}(n)q^n=f_2 f_{11}^2 f_3/(f_1^2 f_{22} f_{33})\equiv F/G$.
Thus the asserted section is the second proposed display on p. 23 of v1.

## Two product identities

Use
$$
 t=q(f_2/f_1)^{24},\qquad u=t(q^{11}),\qquad
 h=q(f_2f_{22}/(f_1f_{11}))^2,\qquad L=(1+h)(1+h^2).
$$
Then $tu=h^{12}$. The two inputs are
$$
 qF^8=\frac{t}{(1+t)^2},\qquad (1+t)(1+u)=L^4. \tag{1}
$$
For the first, the paper's (2.11) states
$F=F(q^9)(X^{-1}-q-2q^2X)$ with
$X=f_3 f_{18}^3/(f_6 f_9^3)$.
Modulo 3, $X=(f_2/f_1)^{24}=t/q$ and the bracket is $(1+t)^2/X$.

Here is a direct proof of the degree-11 input. Work first in integral series in $r^{1/4}$, then in the Laurent field over $\mathbb F_3$ in that variable. Use the nome $r$ with $q=r^2$, write
$\theta_j=\theta_j(0,r)$, $\theta_j^*=\theta_j(0,r^{11})$, and keep the products $f_d$ at $q$.
First, over the integers,
$$
 \theta_3\theta_3^*-\theta_4\theta_4^*-\theta_2\theta_2^*
       =4r f_1f_{11}. \tag{2}
$$
To see this, give a pair $(x,y)$ weight $r^{x^2+11y^2}$. Let $I,H$ be the sums over pairs with $d=x-y$ odd, respectively both integral and both in $\mathbb Z+1/2$.
The left side is $2(I-H)$, since negating $y$ interchanges the two parities of the difference for half-integral pairs. Euler's pentagonal expansion gives
$$
 r f_1 f_{11}=\sum_{j,k\in\mathbb Z}(-1)^{j+k}
 r^{((6j+1)^2+11(6k+1)^2)/12}.
$$
Put $x+11y=6j+1$ and $x-y=6k+1$. This gives precisely $I-H$ restricted to $d\equiv1\pmod6$, since $2y=j-k$. Indeed the inverse is $k=(d-1)/6,\ j=k+2y$, the sign is $(-1)^{2y}$, and $(x+11y)^2+11d^2=12(x^2+11y^2)$.
Simultaneous negation supplies the class $-1$. In the only remaining class $d\equiv3\pmod6$, the norm-preserving involution
$$
 (x,y)\longmapsto (y-5d/6,\ y+d/6)
$$
interchanges the two lattices and sends $d$ to $-d$. This proves (2).

Now work modulo 3. Put $\alpha=\theta_2^4/\theta_3^4$ and let $\beta$ be its starred version. Jacobi's product and quartic identities give
$$
 \theta_2=2r^{1/4} f_2^2/f_1,\quad
 \theta_3\theta_4=f_1^4/f_2^2,\quad
 1-\alpha=\theta_4^4/\theta_3^4,\quad
 t=\frac{\alpha^2}{1-\alpha}
$$
(the last expression before reduction is $256t$). Divide (2) by $\theta_3\theta_3^*$ and write
$$
 x=\frac{\theta_2\theta_2^*}{\theta_3\theta_3^*},\qquad
 y=\frac{\theta_4\theta_4^*}{\theta_3\theta_3^*},\qquad
 z=\frac{4r f_1 f_{11}}{\theta_3\theta_3^*}.
$$
Then $x+y+z=1,\ x=hz,\ z^3=xy$ (over the integers $z^3=16xy$).
Thus $y=z^2/h$, $z-h/z=-h(1+h)$, and
$$
 y+y^{-1}=h(1+h)^2-1,\qquad
 J=y^2+y^{-2}=\big(h(1+h)^2-1\big)^2+1.
$$
Since $\alpha\beta=x^4=h^6y^2$ and $(1-\alpha)(1-\beta)=y^4$, we have
$(1+\alpha)(1+\beta)=-(1+x^4+y^4)$. Thus
$$
 (1+t)(1+u)=\left(\frac{(1+\alpha)(1+\beta)}{y^2}\right)^2
           =(J+h^6)^2=L^4.
$$
Here $1+t=(1+\alpha)^2/(1-\alpha)$, and expanding gives $J+h^6=-L^2$.

**Optional proof of the first input without (2.11).** Frobenius gives
$\theta_3^4+\theta_2^4=\theta_3\theta_3(0,r^3)+\theta_2\theta_2(0,r^3)=1$ modulo 3.
Indeed, the middle sum counts $x^2+3y^2$ on the union of the integral and half-integral pairs. The map $(x,y)\mapsto (-(x+3y)/2,(x-y)/2)$ preserves that union and the norm and has orbits of length three away from the origin. Consequently
$$
 1+t=\frac{(1+\alpha)^2}{1-\alpha}
     =\frac{1}{(\theta_3\theta_4)^4}=\frac{f_2^8}{f_1^{16}},
$$
which gives the same formula for $qF^8$.

## A change of variable for sections

Let $U_m\sum c_n q^n=\sum c_{mn}q^n$ on Laurent series, $D=q\,d/dq$, and $w=Dh/h$.
For every Laurent polynomial $P$ over $\mathbb F_3$,
$$
 U_9\big(wP(h)\big)=w (U_9P)(h), \tag{3}
$$
where the operator on the right selects powers of the indeterminate of $P$.
Indeed $h=q\prod_{j\ge1}(1+q^j)^2(1+q^{11j})^2$, so $U_3w=w$.
Each logarithmic derivative term $m q^m/(1+q^m)$ is zero for $3\mid m$, and otherwise is fixed by $U_3$ by its alternating expansion.
If $3\nmid k$, then $wh^k=D(h^k)/k$ is killed by $U_3$.
If $3\mid k$, pull out the cube using $U_3(A^3B)=A U_3(B)$.
This proves the rule for 3, hence for 9 by iteration.

## The finite calculation

Put $p=h^{12},\ s=L^4-1-p=t+u$, and
$$
 E=1-h^2+h^3-h^4+h^6,\qquad
 v=\frac{t-u}{h(1-h)L^2}.
$$
We have $v(0)=1$. Expanding $s^2-p=h^2(1-h)^2L^4 E$ and $s'=(1-h)L^3$ gives
$$
 v^2=E,\qquad w=v/L,
$$
since $Dt=t$, $Du=-u$, and $Ds=t-u$.
Define
$$
 a=-(1+h)(1-h)^4,\qquad b=1+h^2,\qquad T=a+bv.
$$
Then
$$
 (a+bv)(a-bv)=-h^5,\qquad
 h T^2=\frac{u(1+t)}{1+u}. \tag{4}
$$
For the second equality multiply by $L^4$ and compare with
$u(1+t)^2=-((1+p)s+p)-(p-1)(t-u)$.
The two polynomial checks are
$$
 hL^4(a^2+b^2E)=-((1+p)s+p),\qquad
 L^4ab=(p-1)(1-h)L^2.
$$
As $a-bv$ has constant term 1, $T$ starts with $-h^5$.

Set $R=q^{10}(G/F)^8$. By (1) and (4),
$$
 R=\frac{u(1+t)^2}{t(1+u)^2}=h^{-10} T^4.
$$
Write $L T^4=C+Bv$, where
$$
 C=L(a^4+b^4 E^2),\qquad B=Lab(a^2+b^2 E).
$$
As $1/v=E^4/v^9$, we obtain
$$
 R=w h^{-10}\left( C E^4/v^9+B\right).
$$
Only the following coefficients of the two polynomials are needed. The degrees are 47 and 20, respectively, so the table is exhaustive.

| exponent in $h$ | 1 | 10 | 19 | 28 | 37 | 46 |
|---|---:|---:|---:|---:|---:|---:|
| $CE^4$ | −1 | 0 | 1 | 1 | 0 | −1 |
| $B$ | 1 | 0 | 1 | 0 | 0 | 0 |

These rows are the coefficient vectors of $a,b$, respectively. Multiplication by $h^{-10}$ followed by extraction turns exponents $1,10,19,\ldots$ into $-1,0,1,\ldots$. Thus (3), pulling out the ninth power, gives
$$
 U_9 R=\frac{w}{h}(a/v+b)=\frac{T}{hL}. \tag{5}
$$
To identify this product without choosing any fractional powers, observe from (1) that
$$
 (q^6 F^4 G^4)^2=\frac{h^{12}}{L^8},\qquad
 q^6 F^4G^4=\frac{h^6}{L^4}
$$
by leading terms. Hence
$$
 (U_9 R)^4=\frac{h^6}{L^4}R=(q^4 G^3/F)^4.
$$
The leading term in (5) is $-q^4$, so $U_9 R=-q^4 G^3/F$ (the fourth power is injective on series with constant term 1).
On the other hand $R=q^9(G/F)^9\,qF/G$, giving
$U_9 R=q^2(G/F)S(F/G)$. Cancellation proves the claim.

## The second assertion of (7.4)

Equation (1) gives
$$
 F^2=\frac{(t/q)(1+t)}{F^6(1+t^3)}.
$$
The series $t/q=(f_2/f_1)^{24}$ and both denominator factors are supported on powers of $q^3$. Thus $F^2$ has only residues 0 and 1 modulo three. Consequently $q^2 F(q^{11})^2$ has no exponents divisible by three. Taking coefficients of $q^{3n}$ in the first formula gives $B_{11,3}(27n+8)\equiv0\pmod3$, the second assertion of [equation (7.4)](https://arxiv.org/pdf/2612.27900v1#page=22). The $B_{7,6}$ assertion in that equation is separate.

## Alternative derivation of the degree-11 identity

A second derivation uses the Weber equation directly. In [Vasuki, p. 6, proof of Theorem 2.4](https://ajmaa.org/searchroot/files/pdf/v3n2/v3i2p18.pdf#page=6), the factor $X(A,B)=0$ says
$$
 A^{12}+B^{12}=AB\,P((AB)^2),\quad
 P(Z)=Z^5-11Z^4+44Z^3-88Z^2+88Z-32,
$$
where $A=W(Q), B=W(Q^{11})$ with $W(Q)=Q^{-1/24}\prod_{n\ge1}(1+Q^{2n-1})$. Take $Q=-q$, using consistent fractional powers. Then $A^{24}=-1/t, B^{24}=-1/u, (AB)^2=-1/h$. Equivalently one may square first, then substitute, so there is no choice of roots. Multiplication of the squared equation by $-h^{12}$ gives
$$
 t+u=2h^6+h\big(h^5P(-1/h)\big)^2.
$$
Modulo 3, $h^5P(-1/h)=-(1-h)(1+h^2)^2$. Thus
$$
 (1+t)(1+u)=(1+h^2)^4\big((1+h^2)^2+h(1-h)^2\big)=L^4.
$$

## References and checks

* [Alanazi and Saikia, arXiv:2612.27900v1](https://arxiv.org/pdf/2612.27900v1#page=23), p. 23, second unnumbered prediction, with [(1.2) on p. 2](https://arxiv.org/pdf/2612.27900v1#page=2) and [(2.11) on p. 7](https://arxiv.org/pdf/2612.27900v1#page=7).
* [Jacobi triple product, DLMF 17.8.1](https://dlmf.nist.gov/17.8.E1) gives Euler's expansion on setting the base to $q^3$ and the argument to $q^2$. [DLMF 20.5.2–4](https://dlmf.nist.gov/20.5.E2) at zero give the theta products, and [DLMF 20.7.1](https://dlmf.nist.gov/20.7.E1) at zero gives the quartic identity.
* For related degree-11 algebra, see [K. R. Vasuki, On Some Ramanujan’s Schläfli Type Modular Equations, AJMAA 3(2), Art. 18 (2006)](https://ajmaa.org/searchroot/files/pdf/v3n2/v3i2p18.pdf#page=6), proof of Theorem 2.4, polynomial $X(A,B)$. The lattice proof above is independent of this reference.
* Run `python3 -IB eleven.py` here to reproduce the checks. Exact polynomial identities passed. A separate integer test of (2) through degree 800 in the theta nome passed, as did direct product tests of both sections for indices 0 through 200 (input degree 1808). These truncations are checks only. The polynomial table is exhaustive.
