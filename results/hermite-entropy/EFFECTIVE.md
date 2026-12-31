# Uniform bound from even order 160 onward

**Theorem.** Let m ≥ 160 be even. Suppose X matches the standard Gaussian G in moments below m, with Δ = E G^m − E X^m > 0. Then D(X || G) ≥ Δ²/(2m!). For the normalized sum of N independent copies, multinomial expansion preserves the matching and replaces Δ by N^{1−m/2}Δ. This gives the inequality after (13) of Harremoës, Johnson and Kontoyiannis for all sample sizes at these orders with orthonormal Hermites.

Throughout, φ is the standard Gaussian density, He denotes monic probabilists' Hermites, H_j = He_j/√(j!), and τ = Δ/√(m!). Taking expectations of He_{m/2}² bounds τ by 1/√binom(m,m/2) ≤ √(m+1) 2^{−m/2}. Put Ψ(s)=exp(−s)−1+s and F(s)=2Ψ(s)/s², with F(0)=1. We have F(s)=2∫₀¹(1−z)e^{−zs} dz, hence F is decreasing and convex. It suffices to produce a real polynomial P of degree m with leading coefficient 1/√(m!) such that
$$
  \int F(\tau P)P^2\varphi\,dx\le 1.                     \tag{1}
$$
Indeed the entropy test −τP and log z ≤ z−1 give D ≥ τ(E P(G)−E P(X)) − ∫Ψ(τP)φ. The first term is τ² by moment matching.

## 1. Hermite estimates at fixed degree

Let k ≥ 64 be an integer. Write
$$
 h=k+1/2,\quad n=h^{1/3},\quad p=\sqrt{h-x^2/4},\quad
 a=2\sqrt h-h^{-1/6},\quad u=H_k\sqrt\varphi .
$$
Here p is used inside the two turning points. We have u''+p²u=0, ∫u²=1. We will show
$$
 E=u^2+(u'/p)^2 \le .55/p \quad(|x|\le a).              \tag{2}
$$
Set B(w)=h^{1/12}u(2√h−wh^{−1/6}). We will also use
$$
 \begin{array}{ll}
  .2\le B\le .57,\quad 0<B'\le .3 & (0\le w\le 1),\\
  0<B\le .4,\quad 0<B'\le .3 & (w\le0),\\
  B>0 & (0\le w\le2.31).
 \end{array}                                               \tag{3}
$$

With ds/dx=p and W=√p u, direct differentiation gives
$$
 W_{ss}+(1+V)W=0,\qquad V=1/(8p^4)+5x^2/(64p^6).
$$
On [0,a], V increases to at most .321 and |p'|/(2p²)≤1/4. Indeed p(a)²=n(1−1/(4n²))≥.984n, and (1−2t)²≤(1−t)³ for t=1/(4n²)≤1/64. The quantity W²+W_s²/(1+V) decreases and W_s²+(1+V)W² increases, in the weak sense. At x=0 both lie in [.31,.32], using He_{2j}(0)=(−1)^j(2j)!/(2^j j!), He'_k=k He_{k−1} and the Wallis bounds
$$
 (\pi(j+1/2))^{-1/2}\le 4^{-j}\binom{2j}j\le(\pi j)^{-1/2}.
$$
Specifically W(0)²=√h u(0)² for k even, W_s(0)²=k (H_{k−1}(0)√φ(0))²/√h for k odd, with the other coordinate zero. Thus W²≤.32 and .31/1.321 ≤ W²+W_s²≤.32·1.321. Since u'/√p=W_s−p'W/(2p²), the squared norm of the shear is at most ((√(4+1/16)+1/4)/2)² <1.284. Multiplying gives (2) using parity.

For w≤0, B,B'>0 by the differential equation and decay at +∞ in x. The signs hold first near +∞, then extend to the whole exterior by convexity. The edge equation is
$$
 B''+(w-w^2/(4n^2)) B=0.
$$
We compare with the solutions f,g of b''+wb=0 with initial data (1,0),(0,1). Their series start at 1,w and successive terms are obtained by multiplying by −w³/((j+3)(j+2)) when the current degree is j. The following rational bounds follow by summing through degree 30 or 31 and bounding the remaining absolute tail by twice the first omitted absolute term, including for the derivatives.

| w | f | g | f' | g' |
|---|---|---|---|---|
| −2 | (2.730,2.732) | (−3.612,−3.610) | (−3.261,−3.259) | (4.675,4.677) |
| 1 | (.838,.840) | (.918,.920) | (−.468,−.467) | (.680,.681) |
| 2.31 | (−.343,−.341) | (.544,.546) | | |

For λ=B'(0)/B(0) we get .696 < λ < .765. In detail, on [−2,0] the coefficient in B''=(−w+w²/(4n²))B lies between −w and −1.032w. For the lower comparison start the equation with coefficient −w at −2 with positive value and zero derivative. For the upper comparison take α=1.032^{1/3}, and start the equation with coefficient −1.032w at −2/α with zero value and positive derivative. The two solutions are positive to the right of their starting points. By the Wronskian derivative, the lower solution's logarithmic derivative is at most B'/B and the upper one's at least B'/B. At zero the bounds are −f'(−2)/g'(−2) and −α f(−2)/g(−2), respectively.

Now b=f+λg is positive through 2.31. Its value there is positive by the table. Any two consecutive zeros in this interval would be at least π/√2.31 apart by the Dirichlet Poincaré inequality and the equation, forcing the first below .25, impossible by the series. Zeros are simple. Also b'(1)>0 by the table. Since B''/B ≥ −w while B is positive, the Wronskian comparison gives B≥B(0)b on [0,2.31] and B'(1)>0. By concavity B increases on [0,1].

At w=1, W=(1−1/(4n²))^{1/4}B(1), so B(1)≤.57. Thus B(0)≤.57/(.838+.696·.918)<.4 and B'(0)≤.765·.57/(.838+.696·.918)<.3. These upper bounds extend to w≤0 by the exterior signs and convexity. For the lower bound at w=0, B(1)≤1.765 B(0) by concavity and at x=a we have |W_s|≤.984^{−1/4} B'(1)+|W|/4 ≤1.22 B(0). Thus .31/1.321 ≤ (1.765²+1.22²) B(0)², yielding B(0)>.2. This proves (3).

## 2. Small deficits

With k=m in Section 1, so n≥5, suppose
$$
 \tau\le \tau_0=5 h^{1/12} \exp(-h+2.1 n).
$$
Use P=H_m. It suffices to check (1) at τ₀ since its left side is convex in τ and equals one at τ=0. By parity consider only x≥0 and use w from Section 1. Here P²φ dx corresponds to B² dw/n, while
$$
 \tau_0 P=5(2\pi)^{1/4} B(w)\exp(2.1 n-nw+w^2/(4n)).
$$
On 0≤w≤1 this is above 100, so F≤2/100. Thus the saving relative to 1 in the integrand, integrated against B² dw, is at least .98·.2²=.0392.

Loss occurs only at w≥2.31 by (3). In [2.31,2n²], (2) gives B²≤.38 since p²=n w(1−w/(4n²)). In [2.31,4] also |B'|≤1.1 by (2). For P negative there, writing y=w−2.31, we obtain
$$
 |\tau_0 P|\le C y e^{-.9 n y},\qquad
 C=5\cdot 1.59\cdot 1.1\exp(-1.05+.267)<4.01.
$$
Indeed the exponent at w=2.31 is at most −1.05+.267, and its derivative is at most −.9n through w=4. For w≥4 the exponent lies below its chord from 4 to 2n² of slope at most −.45 n. Thus there |τ₀P|≤4.01 exp(−1.69·.9 n−.45 n(w−4)). Both bounds are less than .34. For 0≤s≤.34, F(−s)−1≤.38s by convexity and the value at .34. Consequently the total loss against B² dw is at most
$$
 .38^2\cdot4.01\left((.9n)^{-2}+e^{-1.69\cdot.9n}/(.45n)\right)<.030.
$$
This proves (1) since ∫P²φ=1.

## 3. Polynomial for larger deficits

Suppose now τ>τ₀ (with τ₀ still defined using m). Vary k between ⌈.4m⌉ and m, retaining the definitions h=k+1/2, n=h^{1/3}. Write
$$
 r=m-k,\quad R=r/n,\quad b=r^2/h=R^2/n,\quad
 q=r/h=R/n^2\le1.5,\qquad
 d^2=k!h^r/m!,\quad D=.4+.3R,\quad \delta=\tau d e^h h^{-1/12}.
$$
By midpoint sums for the concave logarithm,
$$
 L=-\log d^2=\sum_{j=1}^r\log(1+(j-1/2)/h),\quad
 b\max(.35,1/2-q/6)\le L\le b/2.                         \tag{4}
$$
Indeed L≥h∫₀^q log(1+z) dz. The integral divided by q² decreases and exceeds .35 at 1.5, and log(1+z)≥z−z²/2. The upper bound uses log(1+z)≤z.

Choose the largest k with δD≤3. At k=⌈.4m⌉ we have h≤.41m, r≥.59m, b≥.84m, D≤m. Thus δD≤m√(m+1)exp((.41−.147−(log 2)/2)m)<3 for m≥160. Conversely for R≤2.1, (4) and τ>τ₀ give
$$
 \delta D > 5D \exp((2.1-R)n-R^2/(4n))>3.
$$
For R≥1.4 use D≥.82 and n≥4, and for R<1.4 use D≥.4 and (2.1−R)n>2.8. Hence k<m and R>2.1. When k increases by one, D decreases and the ratio of the new d² to the old is (1+1/(2h))(1+1/h)^{r−1}≤e^q. Maximality gives
$$
 3 e^{-1-q/2}/D<\delta\le3/D.                             \tag{5}
$$

With T,U the two kinds of Chebyshev polynomials and z=x/(2√h), take
$$
 P=d\left[H_k(x)T_r(z)-
 \frac{H_k'(x)-x H_k(x)/2}{\sqrt h} U_{r-1}(z)\right].     \tag{6}
$$
Both terms give half the desired leading coefficient, and P is even. Write Q=P√φ/d. For |x|<2√h put θ=arccos z. The products in the next display are extended to the endpoints by continuity. Then
$$
 Q=u\cos(r\theta)+v\sin(r\theta),\qquad v=-u'/p.
$$
The target (1) is exactly ∫Q² F(τP) dx ≤ e^L. We estimate separately the interior squared integral, the loss where the test is negative and the exterior integral.

## 4. Interior squared integral

On [−a,a] set Y=−u sin(rθ)+v cos(rθ), A=p²+r/2. From θ'=−1/(2p), u'=−pv and v'=pu−p'v/p, we obtain
$$
 (pQY)'= A(Q^2-Y^2)-p'E\sin(r\theta)\cos(r\theta).
$$
As Q²+Y²=E, integration by parts gives
$$
 \int_{-a}^a (Q^2-E/2)dx =
 \left[\frac{pQY}{2A}\right]_{-a}^a+
 \int_{-a}^a\left(\frac{pQY A'}{2A^2}
 +\frac{p'E\sin(r\theta)\cos(r\theta)}{2A}\right)dx.
$$
By (2) the absolute boundary and first integral contributions are each at most .55/(2A(a)), using |QY|≤E/2 and ∫|A'|/A²≤2/A(a). The last contribution is at most .55/(4p(a)²) since ∫|p'|/p³≤1/p(a)². For rotation zero the last term vanishes and the boundary term is positive by (3) and parity, so subtracting this identity at rotation zero gives
$$
 \int_{-a}^a (Q^2-u^2)dx\le
 \frac{.55}n\left(\frac{.75}{.984}+\frac1{.984+R/2}\right).
$$

In the two edge intervals use 0≤w≤1 and p²≥.984 n w. On R^{−2}≤w≤1, Q²−u²≤v²≤.09 h^{−1/6}/(.984w) by (3). On 0≤w<R^{−2}, |v sin(rθ)|≤.3 h^{−1/12}R since |sin(rθ)|≤r sin θ. Thus Q²−u²≤h^{−1/6}(.36R+.09R²). Integrating both edges and using ∫u²=1 yields
$$
 \int_{|x|\le 2\sqrt h} Q^2\,dx\le1+J(R)/n,\qquad
 J(R)=.55\left(\frac{.75}{.984}+\frac1{.984+R/2}\right)
 +.18+.367\log R+.72/R.                                 \tag{7}
$$

## 5. Cost where the interior polynomial is negative

Write
$$
 C(R)=\max(.75,.57+.068R),\qquad w_0=2.4/R^2<1.
$$
On the right half 0≤x≤2√h, if Q<0 then
$$
 w\ge w_0,\qquad h^{1/12}|Q|\le C(R).
$$
For w≥1 this follows from (2). On [0,1] the two amplitudes u,v are positive by (3), so rθ≥π/2 is necessary. Here θ=2 arcsin(√w/(2n))≤1.01√w/n and θ/sin θ≤1.02. For t≥0, −sin t≤.22t. Indeed for π≤t≤1/.22 the maximum of −sin t/t is at tan t=t in (4.45,4.5), with value below 1/√(1+4.45²)<.22. The remaining t follow immediately. Thus the negative contribution of v sin(rθ) has scaled size at most .3·1.02·.22 R <.068R, proving both assertions.

Let g(w)=−nw+w²/(4n). By (5), |τP|≤4.77 C(R)e^{g(w)}/D where Q<0. For w≥w₀, g(w)≤−.984nw₀, and we put
$$
 T=4.77 C(R) e^{-.984nw_0}/D.
$$
Convexity gives F(τP)−1≤(F(−T)−1) e^{g(w)+.984n w₀} on this negative set. For w₀≤w≤1 use g(w)≤−.984nw, and for 1≤w≤2n² use the chord through the endpoints with slope at most −.484n. This yields
$$
 \int_{w_0}^{2n^2} e^{g(w)+.984nw_0}\,dw
 \le \frac{1.05}{n}\left(1+e^{-.984n(1-w_0)}\right)
$$
since 1/.984 and 1/.484−1/.984 are both at most 1.05. By parity the total cost is at most
$$
 \int_{|x|\le2\sqrt h} Q^2 (F(\tau P)-1)\,dx\le N/n,
 \qquad N=\frac{2.1 C(R)^2}{n}(F(-T)-1)(1+e^{-.984n(1-w_0)}).     \tag{8}
$$

## 6. Exterior integral

On x=2√h+y, y≥0, put t=√h y and z=cosh η, so η≤√(t/h). By (3) and monotonicity of sinh s/s,
$$
 0<Q=u\cosh(r\eta)-\frac{u'}{\sqrt h}
 \frac{\sinh(r\eta)}{\sinh\eta}
 \le h^{-1/12}\left(.4\cosh(\sqrt{bt})+
 .3R\frac{\sinh(\sqrt{bt})}{\sqrt{bt}}\right).
$$
Under e^{−t}dt on [0,∞) the two hyperbolic factors on the right integrate to at most e^{b/4}(1+b/4) and e^{b/4}. Indeed their power series after integration have coefficients j!/(2j)! and j!/(2j+1)!, dominated respectively by (j+1)/(4^j j!) and 1/(4^j j!) by induction. Using Ψ(s)≤s for s≥0, √φ≤(2π)^{−1/4}e^{−h−t}, (5) and parity gives
$$
 \int_{|x|\ge2\sqrt h} Q^2 F(\tau P)\,dx
 \le \frac4{\tau d}\int_{2\sqrt h}^\infty Q\sqrt\varphi\,dx
 \le Z/n,\qquad
 Z=\frac{2.53}{3n}e^{1+q/2+b/4}D(D+.1b).                  \tag{9}
$$

## 7. Constant comparison

By (7)–(9), it suffices to bound (J+N+Z)/(R²e^{b/4}) above by
$$
 G_*=(e^L-1)/(b e^{b/4}).
$$
For l≤R≤s with 2.1≤l<s≤6, put
$$
 \begin{split}
 j&=J(l)/l^2,\qquad t_* =4.77\frac{C(l)}{D(l)}e^{-.984\cdot4\cdot2.4/s^2},\\
 v_*&=\frac{2.1}4\left(\frac{C(l)}l\right)^2(F(-t_*)-1)
       (1+e^{-.984\cdot4(1-2.4/l^2)}),\\
 z_*&=\frac{2.53}{12}e^{1+s/32}\frac{D(l)}l\left(\frac{D(l)}l+.025s\right).
 \end{split}
$$
Here D(R)=.4+.3R. The ratios J(R)/R², C(R)/R, C(R)/D(R) and D(R)/R all decrease by inspection or differentiation. Since q≤s/16, b/R≤s/4 and n≥4, the required left side is at most
$$
 j e^{-l^2/(4n)}+(4/n)(v_*+z_*)\le
 \max\{j, j e^{-l^2/16}+v_*+z_*\},
$$
by convexity in 4/n. On the right, e^L−1≥L e^{L/2}, so (4) gives G_*≥(.5−s/96)exp(−s³/768). Rounded outward, the elementary substitutions are

| [l,s] | j upper | v_* upper | z_* upper | left upper | G_* lower |
|---|---|---|---|---|---|
| [2.1,2.25] | .337 | .017 | .165 | .440 | .469 |
| [2.25,3] | .292 | .036 | .167 | .417 | .452 |
| [3,4] | .163 | .031 | .151 | .276 | .421 |
| [4,6] | .093 | .028 | .153 | .216 | .330 |

For R≥6 the same bounds for j,v_* with l=6 and s=∞ give (J+N)/(R²e^{b/4})≤.043+.019=.062. Since q≤min(1.5,√b/8) and b/R≤√b/2, the remaining ratio satisfies
$$
 \frac{Z}{R^2e^{b/4}}\le \frac{2.53}{12}e^{1+\min(.75,\sqrt b/16)}
 \cdot .367(.367+.05\sqrt b).
$$
This is below .21 for b≤36 and below .05√b for b≥36. For b≤6, (4) yields L≥.448b, hence G_*≥.448 exp(−.026·6)>.38. For 6≤b≤16, 16≤b≤36 and b≥36, respectively, we have L≥λb with λ=5/12, .375, .35. On each interval the function
$$
 (e^{(\lambda-.25)b}-e^{-b/4})/b
$$
is increasing, by differentiation. Thus G_*>.4 in the first two intervals. On the final interval even this function divided by √b is increasing and its value at 36 exceeds .16. These comparisons complete the proof of (1).
