# The index and eventual rank of a uniform Brauer diagram

Choose one of the $(2n-1)!!$ matchings uniformly. Let $I_n$ be
its positive semigroup index and $S_n$ its stable rank. Use the
[exact enumeration](PROOF.md) with all circle weights equal to one.

**Theorem.** The limiting laws are Kolmogorov for $I_n/\sqrt n$
and Rayleigh of scale one for $S_n/\sqrt n$. More explicitly, for
$x>0$,
$$
 \begin{aligned}
 \lim_{n\to\infty}\Pr(I_n\le x\sqrt n)
     &=1+2\sum_{j\ge1}(-1)^j e^{-2j^2 x^2},\\
 \lim_{n\to\infty}\Pr(S_n\le x\sqrt n)
     &=1-e^{-x^2/2}.
 \end{aligned}
$$
All positive moments converge. In particular
$$
 \mathbb E I_n\sim \sqrt{\pi n/2}\log 2,\qquad
 \mathbb E S_n\sim \sqrt{\pi n/2}.
$$
These are marginal laws. They involve no assumption of independence.

## The coefficient estimate

Let $U=U(z)$ be the series vanishing at zero with $U=z(1+U^2)$.
Write
$$
 C_n=[z^n]\,(1-2z)^{-1/2}=2^{-n}\binom{2n}{n}=(2n-1)!!/n!,
 \qquad
 T_n(m)=\frac{[z^n]U^m(1-2z)^{-1/2}}{C_n}\quad(m\ge0).
$$
There are absolute constants $A,c>0$ such that, for $n\ge1$,
$$
 0\le T_n(m)\le A e^{-c m^2/n}.
 \qquad
 T_n(m_n)\longrightarrow e^{-a^2/2}
       \quad\text{if }m_n/\sqrt n\to a<\infty.                 \tag{4}
$$

Here are details including the parity issue. Let $p_k(m)$ be the
probability that the simple symmetric walk on the integers starting
at zero is at $m$ after $k$ steps. Then
$$
 [z^k]\frac{U^m}{\sqrt{1-4z^2}}=2^k p_k(m).
$$
Indeed the generating series on the right satisfy the nearest-neighbor
recurrence with the central binomial series at zero. The series
on the left do as well, and the recurrence determines each successive
coefficient. Thus
$$
 T_n(m)=\frac{2^n}{C_n}
     \sum_{h=0}^n \binom{1/2}{h} p_{n-h}(m).                  \tag{5}
$$
This uses $(1-2z)^{-1/2}=(1+2z)^{1/2}(1-4z^2)^{-1/2}$.

For $0\le k\le n$, the binomial masses satisfy
$p_k(m)\le A(k+1)^{-1/2}\exp(-c m^2/n)$, enlarging constants
when necessary. Indeed the central mass is $O((k+1)^{-1/2})$
by Stirling, and the ratio at $l+2$ to that at $l\ge0$ of the
appropriate parity is $(k-l)/(k+l+2)\le\exp(-(l+1)/(k+1))$
up to the boundary. The absolute values of the coefficients
$\binom{1/2}{h}$ are $O((h+1)^{-3/2})$. In (5) the part with
$h\le n/2$ is therefore bounded before normalization by
$O(n^{-1/2})\exp(-c m^2/n)$. The part with $h>n/2$ has bound
$O(n^{-1})\exp(-c m^2/n)$ by summing $(k+1)^{-1/2}$. Since
$2^n/C_n\sim\sqrt{\pi n}$ this proves the uniform estimate.
Positivity follows from the defining series.

For each fixed $h$, Stirling's formula on the allowed parity gives
$$
 p_{n-h}(m_n)=\sqrt{\frac{2}{\pi n}}e^{-a^2/2}
                  +o(n^{-1/2}).
$$
The other parity has mass zero. The even and odd subsums of
$\sum_{h\ge0}\binom{1/2}{h}$ each equal $1/\sqrt2$, by evaluating
the absolutely convergent binomial series at $1$ and $-1$.
On either subsequence of fixed parity of $n-m_n$, use the preceding
bounds to truncate $h$ at a fixed large value with arbitrarily
small limiting error. This proves (4).

## The index

The polynomials in (3) of the [enumeration](PROOF.md) satisfy
$$
 P_i=\frac{1-U^{2i+2}}{(1-U^2)(1+U^2)^i},
$$
by their recurrence. Consequently for $i\ge1$ the series for index
at most $i$ equals
$$
 \frac{1}{\sqrt{1-2z}}\,
 \frac{\sqrt{(1-U^{2i+2})(1-U^{2i+4})}}{1+U^{2i+3}}.          \tag{6}
$$
Expand the last factor in powers of $U$ and group by degree in the
three quantities $U^{2i+2},U^{2i+4},U^{2i+3}$. The terms of total
degree $j$ have exponents
$$
         m=(2i+2)p+(2i+4)q+(2i+3)k,\qquad p+q+k=j,
$$
and the sum of their absolute coefficients is at most
$(\sum_{p\ge0}|\binom{1/2}{p}|)^2$, independent of $i,j$.

For $i=\lfloor x\sqrt n\rfloor$ and fixed $j$, each such $m$
satisfies $m/\sqrt n\to 2jx$. Its contribution after coefficient
extraction and normalization uses exactly $T_n(m)$. The signed sum
of coefficients at total degree $j$ is
$$
     [t^j]\frac{1-t}{1+t}=
     \begin{cases}1&j=0,\\2(-1)^j&j\ge1.\end{cases}
$$
Equation (4) supplies a summable majorant of the form
$A'\exp(-c' j^2 x^2)$ for large $n$. Passage to the limit in
(6) proves the first formula. The limiting function tends to zero
as $x\downarrow0$. For example, write it as
$\sum_{j\in\mathbb Z}(-1)^j f(jx)$ for $f(t)=e^{-2t^2}$.
Replacing $f(jx)$ by a forward second difference multiplies this
sum by four. The sum of absolute second differences is bounded by
$x\int_{\mathbb R}|f''|$ by integrating twice on intervals of
length $x$. The limit at infinity is one.

For $x\ge1$ the terms of degree $j\ge1$ in (6) give a uniform bound
$\Pr(I_n>x\sqrt n)\le A''e^{-c''x^2}$ after summation, since
$2i+2>2x\sqrt n$. Thus all positive moments converge.
The alternating partial sums of the limiting tail are bounded by
$2e^{-2x^2}$ and may be integrated by dominated convergence.
The first moment is $\sqrt{\pi/2}\sum_{j\ge1}(-1)^{j-1}/j$,
giving the stated constant.

## The stable rank

Let $i$ tend to infinity coefficientwise in (2), with $v=1$ and
$y_\ell=y^\ell$. Since $Q_i\to 1+U^2$, the series is
$\sqrt{1+U^2}/(1-yU)$. For $0\le s\le n$ with $n-s$ even, put
$k=(n-s)/2$. Then
$$
 \Pr(S_n=s)=
 \frac{[z^{n-s}]\,(1+U^2)^{s+1/2}}{C_n}
   =\frac{2s+1}{2n+1}\frac{\binom{n+1/2}{k}}{C_n}.             \tag{7}
$$
Other probabilities vanish. The coefficient follows by Lagrange
inversion with $V=U^2=z^2(1+V)^2$, also holding directly at $k=0$.

The ratio $\binom{n+1/2}{k}/\binom{n}{k}$ is the product of
$1+1/(2j)$ for $n-k<j\le n$. It is bounded absolutely and tends
uniformly to $\sqrt2$ for $s$ in any fixed multiple of $[0,\sqrt n]$.
By the same binomial estimates as above, uniformly on each such
interval with $u=s/\sqrt n$ on the allowed parity,
$$
        \Pr(S_n=s)=\frac{2}{\sqrt n}u e^{-u^2/2}+o(n^{-1/2}).
$$
For all $s$ the bound is $A (s+1)n^{-1}e^{-c s^2/n}$.
Riemann sums with mesh $2/\sqrt n$ give the Rayleigh law with
all positive moments, including the asserted mean.
