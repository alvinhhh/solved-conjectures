# Positivity of the triangular logarithm by inversion

Fix integers $0\le j<n\le k$ and a real $d\ge0$. We show
$$
 \int_1^\infty \min(k,\lfloor t\rfloor) K_d(t)\,dt>0,\qquad
 K_d(t)=\frac{\prod_{h=j+2}^{n}(t-h)}
                 {\prod_{h=j}^{n}(t+d+h)}.
$$
This is the sign needed for the shifted Jacobi generator. It suffices to compare the absolute mass on $1\le t<n$ with the positive mass beyond $n$. In that comparison one may take $d=0$, since $K_d(t)/K_0(t)$ extends to a positive nondecreasing function. For $j=n-1$ the integrand is positive. For $(j,n)=(0,2)$ the unweighted integral at $d=0$ is $\log(9/8)>0$ by partial fractions. The sign changes just once at $2$ from negative to positive, so both increasing weights preserve strict positivity.

Assume $n\ge3$, $0\le j\le n-2$. Write $x=t/n$, $a_h=h/n$,
$$
 f_h=\frac{1+a_h x}{x+a_h},\qquad
 R_h=\frac{(1-a_h x)(x+a_h)}{(1+a_h x)|x-a_h|}.
$$
Ignore the finitely many roots of the numerator. Under $t'=n^2/t$ the ratio of the two factors $1/[(t+j)(t+j+1)]$, including the Jacobian $n^2/t^2$, is $1/(f_j f_{j+1})$. Each factor $(t-h)/(t+h)$ contributes the full absolute ratio $R_h$. We have $R_n=1$, all $R_h\ge1$ for $0<h\le n$, and the weight ratio is at least $n/t=1/x$. Hence it suffices to prove
$$
 \prod_{h=j+2}^{n-1} R_h\ \ge\ x f_j f_{j+1}. \tag{A}
$$
The unused interval $t'>n^2$ will then ensure strict positivity.

### A product estimate

Suppose $1\le l\le n-1$ and $1\le t<l+1$. For $h=l+1,\ldots,n-1$,
$$
 \tfrac12\log R_h=\operatorname{atanh}(t/h)-\operatorname{atanh}(ht/n^2)
$$
is increasing in $t$ by the power series. Evaluating at $1$, telescoping, and using $\operatorname{atanh}u\le u/(1-u^2)$ gives
$$
 \prod_{h=l+1}^{n-1}R_h\ \ge\
 \frac{n(n-1)}{l(l+1)}\prod_{h=l+1}^{n-1}\frac{n^2-h}{n^2+h}
 \ \ge\ \frac{n(n-1)}{l(l+1)}\frac{2-U}{2+U},
 \qquad U=\frac{n(n-1)-l(l+1)}{n^2-1}. \tag{B}
$$
Indeed the logarithm of the middle product of fractions is at least $-\sum_h 2h/(n^2-1)=-U$, and $e^{-U}\ge (2-U)/(2+U)$ by $\operatorname{atanh}(U/2)\ge U/2$.

### Case 1. $1\le t<j+2$

Put $l=j+1$. If $(2l-1)n+3l(l-1)\ge n^2$, the right side of (A) is at most one. To check, expand the difference
$$
 (x+a_j)(x+a_l)-x(1+a_j x)(1+a_l x)
 =(1-x)[a_j a_l(1+x+x^2)+(a_j+a_l-1)x]
$$
and use $1+x+x^2\ge3x$. In the remaining case we have $n\ge3l-1$, by substitution at $3l-2$ in the quadratic $n^2-(2l-1)n-3l(l-1)$ and monotonicity for $n\ge l+1$.

Now $x f_j\le1$ and $f_l$ decreases in $x$. Thus $x f_j f_l\le(n^2+l)/(n(l+1))$. By (B) it suffices that
$$
 \frac{2-U}{2+U}\ge\frac{l}{n-1}\left(1+\frac{l}{n^2}\right). \tag{C}
$$
For $n=3,4$ we have $l=1$ and direct substitution proves (C). For $n\ge5$ it suffices to test $l=(n+1)/3$. Indeed the derivative of the left side in $l$ is at most $(2l+1)/(n^2-1)\le1/(n-1)$ on this interval, while the derivative of the right side is at least $1/(n-1)$. After substituting $l=(n+1)/3$ and clearing the positive denominator $9n^2(n-1)(26n^2-14n-22)$, the difference in (C) is
$$
 4212+13068u+8586u^2+2298u^3+274u^4+12u^5,\qquad u=n-5.
$$

### Case 2. $j+2\le t<n$

Put $l=\lfloor t\rfloor\ge2$. It suffices to bound the left side of (A) below by $1/x$, since $f_h\le1/x$. If $l\ge n/4$, the single factor $R_l$ suffices. In fact for $a=l/n$ and $x>a$,
$$
 x(1-ax)(a+x)-(1+ax)(x-a)
 =(1-x)\{a(1+x^2)+(2a+a^2-1)x\}\ge0
$$
by $1+x^2\ge2x$ and $4a+a^2\ge1$.

If $l<n/4$, we have $n\ge9$ and $l\le(n-1)/4$. Apply (B) to the subproduct from $l+1$ to $n-1$. Since $U\le n/(n+1)$,
$$
 \frac{2-U}{2+U}\ge\frac{n+2}{3n+2}
 \ge\frac{n+3}{4(n-1)}\ge\frac{l+1}{n-1}.
$$
The middle inequality is $n^2-7n-14\ge0$. The subproduct is thus at least $n/l\ge n/t$. This proves (A) in all cases.
