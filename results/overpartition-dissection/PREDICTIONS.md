# Two eta-product congruences

[Alanazi and Saikia, p. 23](https://arxiv.org/pdf/2612.27900v1#page=23) give the following two numerical predictions. In the notation of their equations (1.1)–(1.2) we prove
$$
\sum_{n\ge0}\overline P_{5,4}(5n+1)q^n
 \equiv 2\frac{f_1^4 f_4^2}{f_2^2}\pmod5,\qquad
\sum_{n\ge0} B_{11,3}(9n+8)q^n
 \equiv 2q^2\frac{f_{33} f_{66}}{f_{11} f_{22}}\pmod3.
\tag{1}
$$
Here $f_d=f_d(q)=\prod_{j\ge1}(1-q^{dj})$. We first reduce the two identities to small eta products. A single modular argument proves both. The [separate dissection](ROGERS.md) gives a second proof of the first identity without the modular-form bound.

## Removing the denominators

Let $q=e^{2\pi iz}$, $\eta_d=\eta(dz)=q^{d/24} f_d$, and let $U_m$ take $\sum a_nq^n$ to $\sum a_{mn}q^n$. Put $E_4=1+240\sum_{n\ge1}\sigma_3(n)q^n$. This Eisenstein series has weight four and is $1$ modulo both primes.

Write $G_P,G_B$ for the two generating functions **before** extracting any subsequence. Each $f_d$ is invertible over the integers and $f_d^p\equiv f_{pd}\pmod p$ for a prime $p$. From the product formulas on [p. 2](https://arxiv.org/pdf/2612.27900v1#page=2) we obtain
$$
G_P=\frac{f_2 f_5^2 f_4 f_{40}}{f_1^2 f_{10} f_8 f_{20}}
 \equiv \frac{f_1^8 f_2 f_4 f_8^4}{f_{10}f_{20}}\pmod5,\quad
G_B=\frac{f_2 f_{11}^2 f_3}{f_1^2 f_{22} f_{33}}
 \equiv \frac{f_1f_2}{f_{11}f_{22}}
 \equiv \frac{f_1 f_2(f_{11}f_{22})^8}{f_{99}f_{198}}\pmod3.
$$

**First identity.** Take $A=\eta_{12}^8\eta_{24}\eta_{48}\eta_{96}^4$ and $C=\eta_{12}^4\eta_{48}^3/\eta_{24}$. With $t=q^{12}$ we have $A\equiv q^{23}G_P(t)f_{10}(t)f_{20}(t)$. The operator $U_5$ selects exactly the terms with $t$-exponent $5n+1$, since $23+12(5n+1)=5(7+12n)$. Thus
$$
U_5 A\equiv q^7 f_2(t)f_4(t)\sum_{n\ge0}\overline P_{5,4}(5n+1)t^n.
$$
Since $C=q^7 f_1(t)^4 f_4(t)^3/f_2(t)$, the first identity in (1) is equivalent to
$$
U_5 A \equiv 2E_4 C\pmod5.
\tag{2}
$$

**Second identity.** Put $D=\eta_8\eta_{16}\eta_{88}^8\eta_{176}^8$ and $H=\eta_{264}\eta_{528}$. Now $t=q^8$ gives $D\equiv q^{89}G_B(t)f_{99}(t)f_{198}(t)$. Since $89+8(9n+8)=9(17+8n)$,
$$
U_3^2 D=U_9 D \equiv q^{17} f_{11}(t)f_{22}(t)\sum_{n\ge0}B_{11,3}(9n+8)t^n.
$$
Here $H=q^{33} f_{33}(t) f_{66}(t)$, so the factor $q^{33-17}=t^2$ accounts for the shift in (1). We need exactly
$$
U_3^2 D \equiv 2E_4^2 H\pmod3 .
\tag{3}
$$

## Levels, characters and cusps

For $g=\prod_{\delta\mid N}\eta_\delta^{r_\delta}$ put
$$
k=\tfrac12\sum r_\delta,\quad
a=\tfrac1{24}\sum\delta r_\delta,\quad
b=\tfrac1{24}\sum (N/\delta)r_\delta,\quad
s=\prod\delta^{r_\delta}.
$$
The data for [Newman's criterion and the cusp test, Theorem 1.1 and Remark 1.2 in Savitt](https://math.jhu.edu/~savitt/papers/pdfs/newman.pdf#page=2) are

| Form | $N$ | $k$ | $a$ | $b$ | Square class of $(-1)^ks$ |
|---|---:|---:|---:|---:|---:|
| $A$ | 5760 | 7 | 23 | 185 | $-2$ |
| $C$ | 5760 | 3 | 7 | 85 | $-2$ |
| $D$ | 4224 | 9 | 89 | 57 | $-2$ |
| $H$ | 4224 | 1 | 33 | 1 | $-2$ |

In particular the two terms of each difference have the same weight and character on $\Gamma_0(N)$. On units the character is the Kronecker symbol $(-2/{\cdot})$. The cusp order has the sign of $\sum r_\delta\gcd(c,\delta)^2/\delta$ at every denominator $c\mid N$. It is positive for each product. For the quotient $C$, writing $g_i=\gcd(c,i)$ gives $g_{24}\le 2g_{12}$ and
$$
4g_{12}^2/12-g_{24}^2/24+3g_{48}^2/48\ \ge\
g_{12}^2/6+g_{48}^2/16>0.
$$
There is no pole on the upper half-plane.

For clarity, $p\mid N$ suffices for $U_p$ to preserve level and character. For $\alpha_j=\left(\begin{smallmatrix}1&j\\0&p\end{smallmatrix}\right)$ and $\gamma=\left(\begin{smallmatrix}a&b\\c&d\end{smallmatrix}\right)\in\Gamma_0(N)$ take $j'\equiv(b+jd)a^{-1}\pmod p$. This permutes $j\bmod p$, and
$$
\alpha_j\gamma=
\begin{pmatrix}a+jc & (b+jd-(a+jc)j')/p\\pc&d-cj'\end{pmatrix}\alpha_{j'}.
$$
The matrix preceding $\alpha_{j'}$ belongs to $\Gamma_0(N)$ and has lower right entry $d\bmod N$. Thus the average $p^{-1}\sum_j g((z+j)/p)=U_p g$ transforms as required. For a cusp represented by $\sigma\in SL_2(\mathbb Z)$, reduce the first column to write $\alpha_j\sigma=\tau T$ with $\tau\in SL_2(\mathbb Z)$ and $T$ upper triangular with positive diagonal. Under the weight-$k$ slash action $T$ preserves positivity of the exponents of $g|_k\tau$. This also verifies the cusp condition, including after the second application of $U_3$.

## Exact finite verification

Both differences have integral coefficients. For either difference $L$ of weight $k$, its square has trivial character. Set $I=N\prod_{\ell\mid N,\ \ell\ \mathrm{prime}}(1+1/\ell)$. If all coefficients of $L$ through $\lfloor kI/12\rfloor$ vanish modulo $p$, the first possible nonzero coefficient of $L^2$ has index greater than $2kI/12$. By [Sturm's theorem, as stated by Griffin and Ono, Theorem 2.2](https://uva.theopenscholar.com/files/ken-ono/files/oddpartitionnumbersrevision.pdf#page=4), $L^2$ vanishes modulo $p$, hence so does $L$ in the power series domain. The criterion applies also at primes dividing the level.

| Difference | $I$ | Inclusive bound | Possible exponents through the bound |
|---|---:|---:|---|
| $U_5 A-2E_4 C$ mod 5 | 13824 | 8064 | $12i+7$, $0\le i\le671$ |
| $U_3^2 D-2E_4^2 H$ mod 3 | 9216 | 6912 | $8i+1$, $0\le i\le863$ |

Run `python3 -IB sturm.py`. The [program](sturm.py) recomputes the levels' divisors, character tests, cusp signs and bounds, then multiplies series by Euler's pentagonal formula. For (2) the left samples the coefficients at $5i+1$ of $f_1^8 f_2 f_4 f_8^4$. Multiplying the compressed series by the unit $f_2$ removes the one denominator on the right. For (3) the left samples $9i-10$ in $f_1f_2(f_{11}f_{22})^8$, with the first two indices negative and taken as zero. The right starts at $i=4$. All 672 and 864 comparisons respectively agree. At every omitted exponent both sides vanish modulo the indicated prime by support. This proves (2) and (3), and therefore (1).
