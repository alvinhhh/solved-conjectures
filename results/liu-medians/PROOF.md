# Cubes of the medians of a non-obtuse triangle

Jian Liu, [*Two inequalities involving circumradius, inradius and medians of an acute triangle*](https://scik.org/aia/article/2023-1/aia-2023-1.pdf#page=21), Advances in Inequalities and Applications 2023, article 1, §4, p. 21, Conjecture 5, (4.5).

**Theorem.** Let $a,b,c$ be the side lengths of a non-obtuse triangle and $m_a,m_b,m_c$ the lengths of the corresponding medians. Then

$$
 m_a^3+m_b^3+m_c^3 \le
 \frac{\sqrt2+5\sqrt5}{8+8\sqrt2}(a^3+b^3+c^3).
$$

Equality holds precisely for right isosceles triangles. In particular the inequality is strict on the acute domain in the paper. Including the right boundary makes the stated equality case attainable.

For a triangle with distinct vertices $A,B,C$, write $a=BC$, $b=CA$, $c=AB$. By the law of cosines, $b^2+c^2-a^2=2bc\cos A$. Its sign therefore distinguishes acute, right and obtuse angles at $A$, and likewise at $B,C$.

## Normalization and a tangent remainder

Let $T=\sqrt{(a^2+b^2+c^2)/4}$. For each side take the pair
$x=a/T,\ y=2m_a/T$, cyclically. All sums below run over the three such pairs. The parallelogram identity applied to the two edge vectors from the vertex opposite $a$ gives $4m_a^2=2b^2+2c^2-a^2$. Thus

$$
 \sum x^2=4,\qquad 0<x^2\le2,\qquad y^2=8-3x^2.
$$

Here $x^2\le2$ follows from $a^2\le b^2+c^2$.

Write

$$
 r=\sqrt2,\quad s=\sqrt5,\quad k=\frac{r+5s}{1+r},
 \qquad d=\frac{3k+9s}{2},\qquad
 \delta=3(5s-k)-d=\frac{21s-9k}{2}.
$$

We will use $k>5$ and $0<\delta<1/300$. Indeed, squaring gives
$141421<10^5 r<141422$ and $223606<10^5 s<223607$.
Cross multiplication gives $52168<10^4 k<52169$, which suffices for both bounds.

The target after scaling is $\sum y^3\le k\sum x^3$. Subtract the tangent in $x^2$ at 1 by putting

$$
 G(x,y)=kx^3-y^3-(k-5s)-d(x^2-1).
$$

Since $\sum(x^2-1)=1$, we have $\sum G=\delta+k\sum x^3-\sum y^3$. It suffices to prove $\sum G\ge\delta$.

For $z\ge0,\ u>0$ set

$$
 H(z,u)=\frac{1-(z/(z+u))^2}{2u}.
$$

Factoring out $(z-u)^2$ gives the identity

$$
 z^3-u^3-\tfrac32 u(z^2-u^2)=(z^2-u^2)^2 H(z,u).
$$

Apply it at $(x,1)$ and $(y,s)$. Because $y^2-5=-3(x^2-1)$, this yields

$$
 G(x,y)=(x^2-1)^2\big[kH(x,1)-9H(y,s)\big].
$$

At $x=r$, we have $y=r$ and the bracket equals $G(r,r)=\delta$ by $k(1+r)=r+5s$.

## A quantitative gap

For fixed $u>0$, $H(z,u)$ decreases with $z$, since $z/(z+u)$ increases. Here $x\le r\le y$. Moreover

$$
 H(x,1)-H(r,1)
 =\frac{r-x}{2(r+1)(x+1)}
 \left(\frac{r}{r+1}+\frac{x}{x+1}\right)
 \ge \frac{r-x}{25}\ge\frac{2-x^2}{75}.
$$

Indeed $r+1,x+1\le5/2$, the parenthesis is at least $1/2$, and $r+x\le3$. Combining both parts of the bracket gives

$$
 G(x,y)\ge (x^2-1)^2\left(\delta+\frac{2-x^2}{15}\right).
$$

Thus every term is nonnegative and vanishes exactly when $x^2=1$.

At least one term has $t=x^2\ge4/3$. For this term

$$
 G(x,y)-\delta\ge (2-t)\left(\frac{(t-1)^2}{15}-\delta t\right).
$$

The parenthesis is positive because $1/135>2/300$. Consequently this term alone is at least $\delta$, with equality exactly at $t=2$. Adding the other two terms proves the inequality.

## Equality and sharpness

Equality forces the normalized squared sides to be $2,1,1$ in some order. Conversely these give the three remainders $\delta,0,0$. In the order $(2,1,1)$ we have $a^2=b^2+c^2$ and $b=c$. Conversely these conditions and the normalization give $(2,1,1)$. The other orders correspond to the other two right vertices.

The triangle with legs $1,1$ and hypotenuse $\sqrt2$ has medians $\sqrt5/2,\sqrt5/2,\sqrt2/2$, respectively, so this equality is attained.

For the strict acute domain, sides $(\sqrt{2-\varepsilon},1,1)$ with $0<\varepsilon<1$ approach the equality case. These are actual acute triangles because the positive side lengths satisfy all three strict squared inequalities and hence the strict triangle inequalities. Continuity of the median formula shows that the constant cannot be decreased there either.
