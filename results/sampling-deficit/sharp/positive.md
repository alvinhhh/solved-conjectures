# Positive two-group products for every n ≥ 21

In the notation of [the finite theorem](proof.md) we prove (2) for \(n\ge21\) and sampling fraction at most \(0.9\). We use (3) and the unconditional omission comparison of Section 3. All interval checks here are reproduced by `python3 -IB positive.py`.

Let \(f=n/N\le0.9,\ L=-\log(1-f),\ H=NL\ge n\). Write
\[
  C=3.3,\qquad R=1.73.
\]
We first show that
\[
                 D/H\le 1+C/\sqrt n<R. \tag{A}
\]
Here and below terminating decimals are exact rationals.

## The rate

Set \(s=\sqrt n,\ w=\sqrt{1-f},\ g=(1+w)^2/4,\ h=0.7w\),
\(i=\lceil hN/s\rceil,\ z=is/N\). These letters are local to this
section. We have \(0.315\le w\le1,\ s>4.5\),
\(f/L\le g\) by \(-\log w\ge2(1-w)/(1+w)\), and
\(h\le z\le h+(1-w^2)/4.5\le0.7\) since the upper bound increases
in \(w\). Also \((i-1)/N<h/s<w^2\), so this is an admissible witness.

For \(x=j/N\), \(0\le j<i\), expand the log of the reciprocal avoidance
factor. For every \(k\ge2\),
\((1-w^{2k})/k\le (1-w^4)/2\), by averaging the decreasing geometric
sequence. Hence
\[
 \log\frac{1-x}{w^2-x}
 =L+\sum_{k\ge1}\frac{1-w^{2k}}k (x/w^2)^k
 \le L+\frac{fx}{w^2}\left(1+\frac{(1+w^2)x}{2(w^2-x)}\right).
\]
Average over \(j\), using mean \(x\le h/(2s)\) and maximum \(x<h/s\).
The probability of missing the witness is at most the full zero-event
probability used in the definition of \(D\). In particular
\[
 \frac{D}{H}\le
 \frac{1}{1-z/s}\left(\frac{\log 3}{iL}+
 \frac{1}{iL}\sum_{j=0}^{i-1}\log\frac{1-j/N}{w^2-j/N}\right).
\]
Using \(s/(iL)=f/(zL)\) and the preceding average bound gives
\[
 s(D/H-1)\le
 \frac{1.1g/z+z+F(w)}{1-z/s},\qquad
 F(w)=\frac{0.35g}{w}
 \left(1+\frac{0.7(1+w^2)}{2(4.5w-0.7)}\right).
\]
We need only prove \(1.1g/z+(1+C/4.5)z+F(w)\le C\).
Replacing \(z\) by \(h\) can only increase the left side because
\((1+C/4.5)hz\le(1+C/4.5)0.49w<1.1g\).
At \(z=h\) the expression is convex in \(w\). Indeed \(g/w\) and
\((1+w^2)/(4.5w-0.7)\) are positive, decreasing and convex on this
interval by differentiation, so their product is convex. The endpoint
inequalities and \(1+C/\sqrt{21}<R\) are checked in the script.

## A joint bound with three terms

Let \(F\) be a nonempty family of samples with probability \(p\). Write
\[
 u=a/N,\quad v=b/N,\quad w=u+v,\quad U=u/w,\quad V=v/w=1-U,\quad h=UV,
 \quad T=nw,\quad k=Hw,\quad J=wD/H .
\]
Thus \(0<U\le1/2,\ 0<w\le1,\ k\ge T\), and \(Duv=khJ\).
Set \(X=A/(nu),\ Y=B/(nv),\ r=\sqrt{\mathbb E_F XY}=s/t\)
in the notation of (2). Suppose (2) fails. By (3) and nonnegativity,
\[
             0<r<1,\qquad \log(3/p)<khJ(1-r)^2. \tag{B}
\]

Define \(I(x)=1-x+x\log x\) on \([0,1]\) by continuity. We claim that for \(\alpha,\beta\ge0\)
\[
 \mathbb E e^{-\alpha X-\beta Y}
 \le \exp\{-kU(1-e^{-\alpha/(kU)})-kV(1-e^{-\beta/(kV)})\}. \tag{C}
\]
Express the exponent using the two omission counts with nonnegative coefficients and apply the comparison in Section 3. The first group then contributes at most \((1-f+f e^{-\alpha/(af)})^a\). To bound this, put probabilities \(L^j/[j!(e^L-1)]\) on integers \(j\ge1\). Their mean is \(L/f\), so Jensen's inequality for \(j\mapsto y^j\), \(0<y\le1\), gives
\[
 (e^L-1)y^{L/f}\le e^{Ly}-1.
\]
With \(y=e^{-\alpha/(aL)}\), this yields \(1-f+f e^{-\alpha/(af)}\le e^{-L(1-y)}\). Raise to \(a\) and use \(aL=kU\). The same calculation for the second group proves (C).

The same bound for one group of size \(a+b\), followed by
conditional Jensen, gives for any event \(E\) of positive probability
and \(\xi=\mathbb E_E[(A+B)/T]\) that
\(\log(1/\Pr(E))\ge k(1-e^{-\alpha/k})-\alpha\xi\).
Taking \(\alpha=-k\log\xi\) for \(0<\xi\le1\) and a limit at zero gives
\[
          k I(\xi)\le\log(1/\Pr(E))\qquad(0\le\xi\le1). \tag{D}
\]

For \(0<z<1/V\) put \(g(x)=x/[-\log(1-x)]\), with \(g(0)=1\),
\(c=g(Vz),\ d=g(Uz),\ \lambda=khz\).
The key pointwise inequality for \(P=X/c, Q=Y/d\) is
\[
 e^{\lambda(1-PQ)}\le
 e^{\lambda(1-P)}+e^{\lambda(1-Q)}+e^{\lambda(2-P-Q)}.
\]
When either variable is at least one, use the other variable's term.
When both are below one use \((1-P)(1-Q)\ge0\).
Each term on the right has expectation at most one by (C), because
\(kU(1-e^{-\lambda/(ckU)})=\lambda\) and likewise for \(d,kV\).
Thus \(p\exp(\lambda(1-r^2/(cd)))\le3\) by Jensen on \(F\).
Combining with (B) gives
\[
 J>K_z(U,r):=\frac{z}{(1-r)^2}
                \left(1-\frac{r^2}{g(Vz)g(Uz)}\right). \tag{E}
\]

For fixed \(z\), the product \(g(Vz)g(Uz)\) increases with \(U\le1/2\)
on its domain. Indeed \(1/g(x)=\int_0^1(1-xt)^{-1}dt\) is log-convex
by Hölder's inequality, so \(\log g\) is concave. Consequently taking
\(z=1-r^2\) and comparing with \(U=0\) proves
\[
             J> I(r^2)/(1-r)^2\ge1+r. \tag{F}
\]
The second inequality is equivalent to \(1-r^2+2r\log r\ge0\),
whose derivative is nonpositive and which vanishes at one.
In particular \(0<r<R-1\). For fixed \(U,z\) the minimum of
\(K_z(U,r)\) on any closed subinterval of \([0,1)\) occurs at an
endpoint, since its derivative has the sign of \(1-r/(cd)\).

## The positive part

Let \(q=\Pr_F(AB>0)\). By (3), (B), and \(\log 3>1\),
\[
 q>1-e^{-khJr(2-r)},\qquad q>r(2-r),\qquad
 T^2hr^2=\mathbb E_F AB\ge q. \tag{G}
\]
For the second bound use \(khJ>(1-r)^{-2}\) and \(e^x\ge1+x\).
Moreover \(khJr(2-r)>2\sqrt{hq}\), since \(k\ge T\) and
\((1+r)(2-r)\ge2\). Thus \(q>2h\). Otherwise \(q\le2h\le1/2\)
and \(-\log(1-q)\le 2q\log 2<\sqrt2 q\le2\sqrt{hq}\), contradicting (G).

Apply (D) to \(E=F\cap\{AB>0\}\), of probability \(pq\). On this event
\(AB\ge A+B-1\) by integrality. Thus
\[
 \xi\le \frac{Thr^2}{q}+\frac1T,\qquad
 I(\xi)< Rh(1-r)^2+\frac{\log^+(1/(3q))}{k}\quad(\xi\le1). \tag{H}
\]
Here \(\log^+ x=\max(0,\log x)\). We give explicit bounds for both sides.

Take any lower bound \(K\ge1\) with \(J>K\) from (E) or (F). By (A)
\[
 T>21K/R,\qquad 1/k<\min\{R/(21K),Rh(1-r)^2\},\qquad
 (\max(K-1,r))\sqrt n<C.
\]
The middle inequality uses (B). Hence if \(a_0=Thr^2,\ b_0=r/(K(2-r))\),
then
\[
 a_0\le C^2h\min\{1,r^2/(K-1)^2\},\qquad
 \xi<\frac{a_0}{1-e^{-a_0/b_0}}+\frac R{21K}. \tag{I}
\]
For \(K=1\) take the minimum as one. The second inequality uses (G).
The quotient is increasing in both variables by \(e^x\ge1+x\).
For any upper bounds \(A_0,B_0>0\) on them we can therefore replace
the quotient by
\[
       A_0+\frac{B_0}{1+d/2+d^2/6+d^3/24},\qquad d=A_0/B_0, \tag{J}
\]
using the exponential series.

If \(U\le1/256\), use \(K=1+r\). Then
\(\xi<C^2/256+(R-1)/2+R/21<1/2\) by (I)–(J).
The right side of (H) is at most
\(Rh(1+\log(1/(6h)))\le(R/256)(1+\log(256/6))<I(1/2)\),
since this bound increases in \(h\le1/256\). This contradicts (H).

## The compact rectangle

The remaining domain is \([1/256,1/2]\times[0,R-1]\) in \((U,r)\).
For a rectangle \([u,v]\times[l,r_1]\), use \(z=(1-t^2)/(1-(1-t)u)\)
where \(t=(l+r_1)/2\). This satisfies \(0<z<1/(1-u)\).
Use the larger of \(1+l\) and the smaller of the two endpoint bounds
in (E) at \(U=u\), rounding reciprocals of \(g\) up. This gives a
uniform \(K\) by the monotonicity and derivative arguments after (E).
Reject if \(K\ge R\). Otherwise put
\[
 A_0=C^2v(1-v)\left(\frac{r_1}{\max(K-1,r_1)}\right)^2,
 \quad B_0=\frac{r_1}{K(2-r_1)},\quad y=Rv(1-v)(1-l)^2,
 \quad q_0=\max\{2u(1-u),l(2-l)\}.
\]
These are valid upper bounds in (I) and a lower bound on \(q\) by (G).
Let \(x\) be (J) plus \(R/(21K)\). Reject if \(x<1\) and
\[
 I(x)\ge y+\min(y,R/(21K))\log^+(1/(3q_0)).
\]
Indeed \(\xi<x\) and \(I\) decreases on \([0,1]\), contradicting (H).
The script subdivides unproved rectangles into four and fails on any
unresolved leaf. All log upper bounds use positive series with explicit
remainders. For \(x\ge1\) it writes \(x=2^e(1+y)/(1-y)\) with
\(0\le y\le1/3\), takes the odd series for \(2\operatorname{atanh}y\)
through degree nine, and adds \(2y^{11}/(11(1-y^2))\) as the tail
bound. It checks the separate upper bound on \(\log 2\) the same way
through degree fifteen. Rounding up the log in \(1-x-x\log(1/x)\)
gives a lower bound as required. The run covers the full rectangle in
345 visits, with 259 leaves and maximum depth six.

This rules out (B) for all \(n\ge21\) and \(f\le0.9\). This completes the large-sample case.
