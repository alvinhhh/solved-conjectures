# Gaussian entropy bound for even orders 2 through 158

Let $G$ be standard normal. Suppose $X$ has finite moments through even order $m\le158$, agrees with $G$ in all lower moments, and has deficit $\Delta=\mathbb E G^m-\mathbb E X^m>0$. The certificate proves
$$
 D(X\Vert G)\ge \frac{\Delta^2}{2m!}
$$
with natural logarithms.

## Reproduction

Place `finite_check.py` and `grid.json` together. With `python-flint==0.9.0` installed, run

```sh
python -I -B finite_check.py
```

A successful run prints

```text
Verified 79 even orders, 450 intervals, 821 positive endpoint checks.
```

## Reduction to endpoints

Put $\tau=\Delta/\sqrt{m!}$. The monic probabilists' Hermite polynomial $\operatorname{He}_{m/2}$ has Gaussian squared norm $(m/2)!$. Moment matching gives
$$
 0\le\mathbb E\operatorname{He}_{m/2}(X)^2=(m/2)!-\Delta,
 \qquad \tau\le\binom m{m/2}^{-1/2}.
$$
For any degree-$m$ polynomial $P$ with leading coefficient $1/\sqrt{m!}$, define
$$
 F(s)=2\int_0^1(1-t)e^{-ts}\,dt,
 \qquad I_P(v)=\mathbb E[P(G)^2 F(vP(G))].
$$
Since $s^2F(s)=2(e^{-s}-1+s)$, the entropy variational inequality with test $-\tau P$ and $\log z\le z-1$ give
$$
 D(X\Vert G)\ge\tau(\mathbb E P(G)-\mathbb E P(X))-\tfrac12\tau^2 I_P(\tau)
 =\tau^2(1-I_P(\tau)/2).
$$
It suffices to certify $I_P(\tau)\le1$. The integral defining $F$ makes it decreasing and convex, so $I_P$ is convex on $[0,\infty)$.

Each row `[k, j]` under key $m$ selects the right endpoint $e^{j/8}$ and the polynomial $P=A_m/\sqrt{m!}$ given by
$$
 A_0=1,\qquad A_1=x,\qquad A_{i+1}=xA_i-\min(i,k)A_{i-1}.
$$
The left endpoint is the preceding right endpoint, or zero for the first row. The first row has $k=m$, so $A_m=\operatorname{He}_m$ and $I_P(0)=1$, also checked exactly. Each row uses its own polynomial at both ends. Convexity covers its entire interval.

The checker requires every even order from 2 to 158 and strictly increasing endpoints. For the final row, it proves $e^{-j/4}\le\binom m{m/2}$ in rational arithmetic. For $x=-j/4$, $n=2m+64$, the Taylor remainder after degree $n$ is at most $(x^n/n!)x/(n+1-x)$ by a geometric series.

## Certified integration

Write $y=x^2$, $a(y)=A_m(x)$. For $q=2,3$, exact descending elimination of powers gives
$$
 a(x^2)^q=C_q+(x-\partial_x)[xR_q(x^2)].
$$
Gaussian integration by parts yields both tails at once,
$$
 T_q(v)=\mathbb E[P(G)^q\mathbf 1_{G^2\ge v}]
 =\frac{C_q\operatorname{erfc}(\sqrt{v/2})+
       \sqrt{2v/\pi}\,e^{-v/2}R_q(v)}{(\sqrt{m!})^q}.
$$

On a panel $l\le y\le h$, translate $a$ by an integer near the midpoint using exact arithmetic. Evaluate the translated polynomial on an interval enclosing the entire panel to bound $L\le P\le U$. Put $M=T_2(l)-T_2(h)$, $N=T_3(l)-T_3(h)$. Monotonicity bounds the panel contribution by $MF(\tau L)$. When $L<U$, integrating the chord of $F(\tau P)$ against $P^2$ times Gaussian measure gives another upper bound,
$$
 MF(\tau U)+[F(\tau L)-F(\tau U)]\frac{UM-N}{U-L}.
$$
Use the smaller upper endpoint. For the unbounded panel $y\ge B$, all coefficients of $a(B+y)$ are checked nonnegative, giving the bound $T_2(B)F(\tau a(B)/\sqrt{m!})$.

Panel endpoints are exact multiples of $2^{-48}$. The checker evaluates $R_q$ at these points exactly and uses Arb balls for the real arithmetic. For $|s|<2^{-40}$, Taylor's theorem in the integral for $F$ gives $|F(s)-1+s/3|\le e^{|s|}s^2/12\le s^2$. Subdivision priorities affect only the choice of panel to bisect. Acceptance requires a complete partition and a certified upper endpoint of the sum at most one.
