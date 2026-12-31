# Sharp bounds for the cevian products

Let $X=PA\cdot PA_1$, $Y=PB\cdot PB_1$, $Z=PC\cdot PC_1$ in a nondegenerate triangle with $a=BC\ge b=CA\ge c=AB$, with $P$ interior and the cevians extended to the opposite sides. For every integer $n\ge1$ and fixed $x,y,z>0$, put

$$
R=4^n,\qquad M=\max(y,z),\qquad N=\max(x,z).
$$

Then

$$
\boxed{\displaystyle
\frac{xX^n+yY^n+zZ^n}{M a^{2n}+N b^{2n}}
<
\frac1R\max\left\{
\frac{x+M}{M+N},\ \frac{R(y+z)}{RM+N}
\right\}.}
$$

The right side is the supremum for **each fixed weight triple**.

The best constant uniform in the weights is $2/(4^n+1)$, already sharp for equal weights. Indeed, the first term inside the maximum is at most one. For the second use $y+z\le M+\min(M,N)$. With $u=N/M$, the ratio $(1+\min(1,u))/(R+u)$ increases up to $u=1$ and then decreases. In particular

$$
X+Y+Z<\frac25(a^2+b^2).
$$

This also gives the sharp uniform replacement $2/5$ in Conjecture 3 on printed p. 51. For $n\ge2$, Conjectures 2 and 4 hold as printed, since

$$
\frac2{4^n+1}<\frac{2}{4^n}\le\frac13\left(\frac34\right)^{n-1}
\quad(3^n\ge 8).
$$

## A short proof of the unweighted bound

Write $P=uA+vB+wC$, where $u,v,w>0$ sum to one. Since $A_1=(vB+wC)/(v+w)$, expanding $u(v+w)|A-A_1|^2$ gives

$$
X=u(vc^2+wb^2)-\frac{uvw}{v+w}a^2,
$$

and likewise cyclically. Thus $X<b^2/4$, $Y,Z<a^2/4$, and

$$
X+Y+Z=\sum_{\rm cyc}a^2vw\left(2-\frac{u}{v+w}\right).
$$

We claim $X+Y+Z\le a^2/2$. If a coefficient is negative, the corresponding barycentric coordinate $d$ exceeds $2/3$. Dropping this term bounds the sum by $2a^2d(1-d)<4a^2/9$. Otherwise replace all side squares by $a^2$. With $q=uv+vw+wu,\ r=uvw$, the sum of the coefficients is

$$
2q-r\sum_{\rm cyc}\frac1{1-u}=2q-\frac{r(1+q)}{q-r}.
$$

It is at most $1/2$ exactly when

$$
q(1-4q)+(1+6q)r\ge0.
$$

This is immediate for $q\le1/4$. Otherwise Schur's degree-three inequality $9r\ge4q-1$ bounds the left side below by $(4q-1)(1-3q)/9\ge0$. Indeed, after sorting the coordinates as $d\ge e\ge f$, Schur's difference $1-4q+9r$ equals $(d-e)^2(d+e-f)+f(d-f)(e-f)$.

Now $a<b+c\le2b$ gives $a^2/2<2(a^2+b^2)/5$. The same proof with the individual caps yields

$$
X^n+Y^n+Z^n\le(a^2/4)^{n-1}(X+Y+Z)
\le 2a^{2n}/R.
$$

## Two estimates for the weighted bound

The argument from here needs only the individual formulas and caps above.

Scale to $b=1$ and put $t=a^2\in[1,4)$. First we prove

$$
4X+Y+Z<1+t/4. \tag{1}
$$

Put $s=v+w$. Using $c^2\le1$ in the positive terms and dropping the subtracted terms in $Y,Z$ gives

$$
4X+Y+Z<5us+t(2-4u/s)vw
\le\max\{5us,\ 5us+t(s^2/2-us)\},
$$

since $0\le vw\le s^2/4$. The first entry is at most $5/4\le 1+t/4$. For the second entry compare with $1+t/4$ at the endpoints of $1\le t\le4$, since both are affine in $t$. At $t=1$ it equals $4s-7s^2/2\le8/7$, and at $t=4$ it equals $s+s^2\le2$. This proves (1).

Set

$$
T=t^n,\qquad U=(4X)^n,\quad V=(4Y)^n,\quad W=(4Z)^n.
$$

In particular $U<1,\ V,W<T$. From (1),

$$
R U+V+W<R+T. \tag{2}
$$

Indeed $V+W\le t^{n-1}(4Y+4Z)<T+4t^{n-1}(1-4X)\le T+R(1-U)$.

We also need

$$
(R-1)U+(R+1)W<R(T+1). \tag{3}
$$

The formula for $Z$ gives

$$
4Z<4w\big[t(1-w)-(t-1)u\big]
\le\frac{[t-(t-1)u]^2}{t}\le t-(t-1)u.
$$

Consequently

$$
T-W>t^{n-1}(t-1)u
\ge\frac{T-1}{n}u\ge\frac{T-1}{R+1}U,
$$

since $U\le4X\le4u$ and $4n\le4^n+1$. Substitution gives (3) using $(R-T)U\le R-T$.

## Combining the weights

It remains to bound $(xU+yV+zW)/(MT+N)$ by the displayed maximum in the theorem. The following consequence of (2) works for either ordering $(D,E)=(V,W)$ or $(W,V)$. For $h>0,\ 0\le k\le1$,

$$
\frac{hU+D+kE}{T+h}
<\max\left\{1,\frac{R(1+k)}{R+h}\right\}. \tag{4}
$$

For $h\le R$, interpolate $D<T$ and (2) with weight $h/R$ on (2) to get $hU+D+(h/R)E<T+h$. If $k>h/R$, the extra contribution after division is at most

$$
(k-h/R)\frac{T}{T+h}\le(k-h/R)\frac{R}{R+h}.
$$

For $h>R$ add $(h-R)U<h-R$ to (2) and use $k\le1$.

* If $x\ge z$, take $h=x/M,\ k=\min(y,z)/M$ and assign $D$ to the larger of $y,z$. This is (4) since $N=x$.
* If $x<z\le y$, increasing $x$ to $z$ leaves both the denominator and the maximum unchanged. Indeed the second entry $R(y+z)/(Ry+z)$ exceeds one and the first is at most one.
* If $z>\max(x,y)$, divide all weights by $z$ and write the new weights as $x,y,1$. Here the goal is

$$
\frac{xU+yV+W}{T+1}<\max\left\{\frac{x+1}{2},\frac{R(1+y)}{R+1}\right\}.
$$

For $y\ge1/R$ increase $x$ to one and apply (4) with $D=W$. For $0\le y\le1/R$, first consider the line

$$
x=x_0(y)=\frac{R-1+2Ry}{R+1}
$$

where the two entries coincide. At $y=0$ the claim is (3). At $y=1/R$ it follows from (4) with $h=1,\ D=W,\ k=1/R$. Both sides are affine along this segment, proving the strict inequality throughout. Below the line in $x$, increase $x$ to $x_0(y)$. Above it, increase $y$ until $x_0(y)=x$. Either change preserves the larger entry and can only increase the numerator.

## Sharpness

In a unit equilateral triangle let $P$ approach the midpoint of $AB$ if $y\ge z$, or of $AC$ otherwise. The two endpoint products approach $1/4$, and the third approaches zero. This gives the first entry divided by $R$.

For the second take $b=c=1,\ a=2-\varepsilon$ and barycentric coordinates $(\varepsilon,(1-\varepsilon)/2,(1-\varepsilon)/2)$ with $0<\varepsilon<1$. As $\varepsilon\downarrow0$, the product formulas give $(X,Y,Z)\to(0,1,1)$, and the denominator tends to $RM+N$. Both limits use only admissible interior points before passage to the limit.
