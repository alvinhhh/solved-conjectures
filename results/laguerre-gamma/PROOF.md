# A uniform distribution violates the quadratic Laguerre bound

Let $X$ have law $P$ uniform on $I=[1/2,3/2]$. Take the Gamma
reference law $Q_s$ with shape $s=\alpha+1$ and rate one. Its density
on $x>0$ is $q_s(x)=x^{s-1}e^{-x}/\Gamma(s)$.
We will use $s=1/100$.

## The proposed inequality

In [Harremoës and Vignat, Conjecture 9, equation (2)](https://arxiv.org/pdf/1102.2536v1#page=3),
the proposed lower bound for $D(P\Vert Q_s)$ is
$(\mathbb E_P T_s(X))^2/2$ when $\mathbb E_P T_s(X)\le0$.
Here $T_s$ is their normalized second Laguerre polynomial.
Differentiating $x^{2+\alpha}e^{-x}$ twice in the
[Rodrigues formula](https://arxiv.org/pdf/1102.2536v1#page=2)
gives $2L_2^\alpha(x)=x^2-2(s+1)x+s(s+1)$.
The normalizing divisor for $L_2^\alpha$ is
$\sqrt{\binom{2+\alpha}{2}}=\sqrt{s(s+1)/2}$, so

$$
T_s(x)=\frac{x^2-2(s+1)x+s(s+1)}{\sqrt{2s(s+1)}}.
$$

The preceding text sets $\alpha>-1$ and specifies order two.
The quantifier over $k$ in the sentence of Conjecture 9 does
not enter its formula or sign condition. The conjecture imposes no
equality between $\mathbb E X$ and the reference mean $s$.

## A pointwise comparison

On $I$, the inequality $(x-1/2)(x-3/2)\le0$ gives
$x^2-2x\le-3/4$. At $s=1/100$ the numerator of $T_s$ is at most
$-3/4+101/10000<-7/10$. The denominator is positive and
smaller than $4/25$, as one sees by squaring. Thus $T_s(x)<-4$
throughout the support, and the proposed lower bound is at least $8$.

The density of $P$ is one on $I$, where $q_s$ is continuous and positive.
In particular $P\ll Q_s$. The log likelihood ratio on $I$ is

$$
\log\frac{1}{q_s(x)}
=\log\Gamma(s)+(1-s)\log x+x.
$$

For $0<s\le1$, convexity of $\Gamma$ between $1$ and $2$ gives
$\Gamma(s+1)\le1$ since both endpoints have value one.
Equivalently, integrate the weighted arithmetic and geometric mean
inequality $t^s\le (1-s)+st$ against $e^{-t}\,dt$ on $[0,\infty)$.
The recurrence now gives $\Gamma(s)\le1/s$.
At our shape, $\log\Gamma(s)\le\log 100<5$, since
$e>1+1+1/2+1/6=8/3$ and $(8/3)^5>100$.
Also $\log x\le x-1\le1/2$ on $I$. Consequently

$$
D(P\Vert Q_s)=\int_I\log\frac{1}{q_s(x)}\,dx
\le 7 < 8 \le \tfrac12(\mathbb E_P T_s(X))^2.
$$

This contradicts the proposed inequality.

## The whole small-shape interval

The same $P$ works for every $0<s\le1/100$. Integrating $x$ and
$x^2$ gives $\mathbb E X=1$ and $\mathbb E X^2=13/12$. Thus

$$
m_s=\mathbb E T_s(X)=\frac{s^2-s-11/12}{\sqrt{2s(s+1)}}<0,\qquad
\frac{m_s^2}{2}>\frac{(11/12)^2}{4(101/100)s}=\frac{3025}{14544s}.
$$

Since $\mathbb E\log X\le\mathbb E(X-1)=0$, the divergence is
at most $1+\log(1/s)$. The function $s(1+\log(1/s))$ is increasing
on $(0,1)$, with derivative $\log(1/s)$. Its value at $1/100$
is less than $6/100<3025/14544$. This proves strict failure
on the stated interval.

Moreover,

$$
0\le\frac{D(P\Vert Q_s)}{m_s^2}
\le \frac{14544}{6050}\,s(1+\log(1/s))\longrightarrow 0
\qquad(s\downarrow0).
$$

No positive constant can replace $1/2$ uniformly over the full
shape range, even for this one fixed distribution. This limiting
argument varies the reference law.
