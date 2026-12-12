# Two obstructions to factorization into polynomials of degree at most three

[Question and sources](README.md) · [Sextic in Lean](../../lean/LiggettSix.lean) · [Quartic in Lean](../../lean/LiggettFour.lean) · [Arithmetic check](verify.py)

We allow any finite number of real polynomial factors of degree at most three, all of whose coefficients are **nonnegative**. Excluding this larger class also excludes a factorization with strictly positive coefficients.

## The adjacent-coefficient condition

Take $f=ABC$, where

$$
\begin{aligned}
A(x)&=100x^2-x+100,\\
B(x)&=50x^2+39x+60,\\
C(x)&=50x^2+106x+65.
\end{aligned}
$$

On multiplying, the coefficients $c_0,\ldots,c_6$ in increasing order are

$$
(390000,\ 885600,\ 1419505,\ 1604116,\ 1281150,\ 722500,\ 250000).
$$

They are all positive. Since $99^2-2\cdot70^2=1$, we have $\sqrt 2<99/70$. The following five positive margins therefore prove the required inequalities with room to spare.

| $i$ | $70c_i^2-99c_{i-1}c_{i+1}$ |
|---:|---:|
| 1 | 93 027 150 000 |
| 2 | 409 703 321 350 |
| 3 | 81 885 657 670 |
| 4 | 155 765 385 000 |
| 5 | 4 831 975 000 000 |

The discriminants of $A,B,C$ are $-39999,-10479,-1764$, respectively. Thus $f$ has no real root, and $A$ is irreducible over $\mathbb R$.

Suppose $f$ had a factorization of the allowed kind. Since $\mathbb R[x]$ is a unique factorization domain, $A$ divides some factor $q$. Write $q=Ar$. Now $r$ is nonzero and has degree at most one. A linear $r$ would give a real root of $f$, so $r$ must be a nonzero constant. But the coefficients of $x$ and $x^2$ in $q$ are $-r$ and $100r$. One is negative. This contradiction disproves the first implication in [Liggett's Conjecture 6](https://celebratio.org/Liggett_T/article/858/).

## The comparison two indices away

Fix any real $a$, put $b=\max\{2,a\}$, and take

$$
g(x)=1+bx+\tfrac14 x^2+bx^3+x^4.
$$

Writing $d_i$ for its coefficients, the only index with $i-2$ and $i+2$ in range is $i=2$. Here

$$
d_1d_3=b^2>a=a d_0d_4.
$$

We show directly that $g$ has no allowed factorization. Its degree is four, so we can set aside one nonconstant factor and multiply the rest together. Degrees add and the product retains nonnegative coefficients. After swapping the two factors if necessary, their degrees are $2+2$ or $1+3$. Both constant terms are positive, with product one. Dividing each factor by its constant term preserves the product.

**Two quadratics.** Write the factors as $1+ux+vx^2$ and $1+sx+tx^2$. We have $vt=1$. The coefficient of $x^2$ is $v+us+t\ge v+t\ge2$, contradicting $d_2=1/4$.

**A linear factor and a cubic.** Write the factors as $1+sx$ and $1+ux+vx^2+wx^3$. Comparing coefficients gives

$$
s+u=b,\qquad v+su=\tfrac14,\qquad w+sv=b,\qquad sw=1.
$$

All four variables are nonnegative. Hence $s,w\le b$ and $v,su\le1/4$. It follows that

$$
u=w(su)\le b/4,\qquad sv\le b/4.
$$

Thus $s,w\ge 3b/4\ge3/2$, contradicting $sw=1$.

This excludes every fixed constant in the alternative condition when the comparison is imposed at all in-range indices. The quartic serves only this purpose. Its middle adjacent ratio is $1/(16b^2)$, well below $\sqrt2$.
