# Taylor enclosure of the finite Hermite integrals

Run `python -IB verify.py` with python-flint 0.9.0 and the accompanying
`grid.json` unchanged. The computation uses exact rational polynomials and
Arb ball arithmetic, including its elementary functions and formal series.

Let $G$ be standard normal with density $\varphi$, $N=\sqrt{m!}$,
$Q_0=1,Q_1=x,Q_{i+1}=xQ_i-\min(i,k)Q_{i-1}$ for $i\ge1$, and
$P(x)=Q_m(x)/N=p(x^2)/N$. The code checks evenness and monicity of $Q_m$.
Write $\Psi(s)=e^{-s}-1+s$. For each even $2\le m\le158$, each grid pair
$(k,j)$ specifies this polynomial from the previous endpoint (initially zero)
to $\exp(j/8)$. Every positive endpoint is checked for each adjacent polynomial.
The code verifies increasing endpoints and
$\binom{m}{m/2}\exp(j_{\rm last}/4)\ge1$, so the intervals cover the
range up to $\binom{m}{m/2}^{-1/2}$.

For fixed $P$, the ratio
$$
 I(\tau)=2E[\Psi(\tau P(G))]/\tau^2
 =2E\left[P(G)^2\int_0^1(1-u)e^{-u\tau P(G)}\,du\right]
$$
is convex in $\tau\ge0$ with $I(0)=E[P(G)^2]$. The negative part of $P$
is bounded, giving integrability and continuity at zero. The first choice
has $k=m$ and the code checks $I(0)=1$ exactly. The 821 positive
endpoint bounds are all strictly below $920127437/10^9$, hence
$I\le1$ throughout each interval.

## Gaussian tails

For a polynomial $q$ in $t=x^2$, descending elimination gives
$q=C+(t-1)A-2tA'$. Differentiating $-x\varphi(x)A(x^2)$ yields
$$
 T_q(b):=E[q(G^2)\mathbf1_{G^2\ge b}]
 =C\operatorname{erfc}(\sqrt{b/2})+2\sqrt b\,\varphi(\sqrt b)A(b).
$$
Thus $T_q(0)=C$. At each endpoint put $s(t)=\tau p(t)/N$ and
$R(z)=2\Psi(z)-z^2$. Choose an integer $b>0$ with all coefficients
of $p(b+u)$ positive, checked exactly. Then $s(t)\ge s(b)>0$ for
$t\ge b$, and
$$
 I-1=\frac{T_{p^2}(0)}{m!}-1-\frac{T_{p^2}(b)}{m!}
 +\frac{2T_p(b)}{N\tau}-\frac{2T_1(b)}{\tau^2}+E_b+
 \frac1{\sqrt{2\pi}\tau^2}\int_0^b e^{-t/2} R(s(t))\frac{dt}{\sqrt t},
 \qquad 0\le E_b\le\frac{2T_1(b)e^{-s(b)}}{\tau^2}.
$$

## Finite integral

Bisect rationally. On the initial panel $[0,h]$ take $c=0$ and
weight $dt/\sqrt t$. On other panels $[c-h,c+h]$ require $c>2h$
and use weight $dt$, absorbing $t^{-1/2}$ into the analytic factor.
Use its branch positive on the positive axis. Let $W$ be the weight mass
($2\sqrt h$ or $2h$) divided by $\sqrt{2\pi}\tau^2$.

Write $s(t)=\sum s_i(t-c)^i$. On $|t-c|\le r$, put
$V=\sum_{i>0}|s_i|r^i,\ Z=|s_0|+V,\ L=V-s_0$.
Then $|s|\le Z$ and $-\Re s\le L$. By the integral remainder
after the quadratic exponential term and separately the triangle inequality,
$$
 |R(s)|\le\min\{Z^3e^{\max(0,L)}/3,\ 2(e^L+1+Z)+Z^2\}.
$$
Multiply this by $W e^{(r-c)/2}$ and, off the initial panel, by
$(c-r)^{-1/2}$ to obtain $M(r)$. The panel is enclosed by
$\pm M(h)$. Alternatively, Cauchy's coefficient estimate on the disc
of radius $2h$ bounds the integrated tail from degree 60 by
$M(2h)\sum_{i\ge60}2^{-i}=2^{-59}M(2h)$.
The first 60 terms are evaluated with Arb. Normalized weight moments of
$(t-c)^i$ are $h^i/(2i+1)$ initially, and elsewhere zero for odd $i$
or $h^i/(i+1)$ for even $i$.

If neither bound meets the local error budget the panel is bisected.
All remainder and roundoff enclosures are retained. Acceptance requires
a finite ball of radius below $10^{-12}$ for $I-1$, and compares its
upper dyadic endpoint plus one with the stated rational threshold exactly.
