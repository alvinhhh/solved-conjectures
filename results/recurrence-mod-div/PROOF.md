# Two quotient digits give a mod-div formula

[Question and scope](README.md) · [Lean statement](../../lean/ModDivAnswer.lean) · [Original polynomial version](../../lean/ModDivOffset.lean)

Write $u\operatorname{div}v=\lfloor u/v\rfloor$ and take the least nonnegative remainder for $v>0$. All sequences start at index zero.

## Statement

Let $t_0,t_1,\ldots$ be nonnegative integers satisfying a homogeneous constant-coefficient recurrence over a field of characteristic zero. We can take an integral recurrence

$$
t_{m+d}+\sum_{j=1}^d q_jt_{m+d-j}=0\qquad(m\ge0,\ d\ge1).
$$

The last section justifies this choice. We allow trailing zero coefficients, so $d$ need not be minimal. Set

$$
Q(z)=1+\sum_{j=1}^d q_jz^j,\qquad
P(z)=Q(z)\sum_{i\ge0}t_i z^i,\qquad
M=\sum_{j=1}^d |q_j|.
$$

The recurrence cancels all coefficients of $P$ in degrees at least $d$. Thus its computation uses only the first $d$ terms. For $X=c^n$ put

$$
B=X^d Q(1/X),\quad H=X^{d-1}P(1/X),\quad U=X^n H,\quad D=X^{d-1}.
$$

**Theorem.** There is an integer $c_0\ge2$ such that for every integer $c\ge c_0$ and every $n\ge1$,

$$
\boxed{\displaystyle
t_n=\big((X+2M)U\bmod ((X+2M)B)\big)\operatorname{div}X^d.}
\tag{1}
$$

The factor $X+2M$ raises the degree of the modulus by one. It has the effect of using $(1+2Mz)P$ and $(1+2Mz)Q$ with order parameter $d+1$. The sequence stays the same.

If $d\ge2$, we can also keep the original polynomials. For all sufficiently large $c$ and **every** $n\ge2$,

$$
\boxed{\displaystyle
t_n=\big((U+X^{d-2}c^{\lceil n/2\rceil})\bmod B\big)
\operatorname{div}D.}
\tag{2}
$$

This is the normalization in [Prunescu, Theorem 7](https://arxiv.org/pdf/2406.06436v1#page=6). Its numerator polynomial $A_s$ is $H$. Indeed, it is the high part of the product of $B$ with $\sum_{i<d} t_iX^{d-1-i}$ after removing the terms of degree below $d$ and dividing by $X^d$. The remaining coefficients are precisely those of $P$, in reverse order padded to length $d$.

## The arithmetic step

By the [div-mod theorem of Prunescu and Sauras-Altuzarra](https://arxiv.org/pdf/2405.04083), apply extraction at a common sufficiently large base to $t$ and to $Kt$, for a fixed positive integer $K$. Use the same denominator and multiply the numerator by $K$. Below we also give a wholly arithmetic proof that both inputs hold uniformly. With $t=t_n$ in this section, the two inputs are

$$
(XU\operatorname{div}B)\bmod X=t,\qquad
(KXU\operatorname{div}B)\bmod X=Kt.
\tag{3}
$$

Write $s=U\bmod B$. Discarding a multiple of $B$ from $U$ changes each quotient by a multiple of $X$. Since $0\le Xs/B<X$, the first input gives $Xs=tB+e$ with $0\le e<B$. The second gives

$$
\lfloor Ke/B\rfloor\equiv0\pmod X.
$$

The integer on the left belongs to $[0,K)$. Take $X\ge K$. The only possibility is zero. Consequently

$$
tB\le Xs,\qquad KXs<(Kt+1)B,\qquad Kt<X.
\tag{4}
$$

The last inequality uses that $Kt$ itself is the remainder in (3). This small carry is the reason for extracting a second digit.

### Removing the correction

Monicity gives

$$
(X-M)D\le B\le (X+M)D.
\tag{5}
$$

Use $K=4M+1$ and $Y=X+2M$. Multiplying (5) by $Y$, with $X\ge K$, gives

$$
X^2D\le YB\le (X+4M)XD.
$$

This follows by expanding $(X+2M)(X\pm M)$ and using $2M^2\le XM$. By (4), $Y s\ge tXD$. For the upper bound use

$$
(Kt+1)(X+4M)
\le KtX+X+4MX=KX(t+1),
$$

where $Kt+1\le X$. Thus $KXYs<(Kt+1)YB\le KX(t+1)XD$. We obtain

$$
tXD\le Ys<(t+1)XD.
$$

Now $YU\bmod YB=Ys$ and $XD=X^d$. This proves (1), including the case $M=0$.

### Keeping the original polynomials

Take $K=2$, $E=X^{d-2}$ and $z=c^{\lceil n/2\rceil}$. Here $D=XE$. We can require

$$
Mt\le z,\qquad 8z\le X,\qquad 4M\le X
$$

simultaneously for all $n\ge2$. Indeed, for $t_n\le R^{n+1}$ with $R\ge1$, it suffices that $c\ge\max(8,4M,((MR+1)R)^2)$. The estimate for $z$ uses $n\le2\lceil n/2\rceil$ and $\lceil n/2\rceil+1\le n$.

Equations (4) and (5) imply

$$
X(s+zE)\ge t(X-M)D+zD\ge tXD.
$$

In the other direction,

$$
\begin{aligned}
2X(s+zE)&<(2t+1)B+2zD\\
&\le (2t+1)XD+\big((2t+1)M+2z\big)D\\
&\le 2(t+1)XD,
\end{aligned}
$$

because $(2t+1)M+2z\le 4z+M\le X$. Also $2t<X$ and $4M\le X$ imply $(t+1)D\le (X-M)D\le B$. Hence

$$
tD\le s+zE<(t+1)D\le B.
$$

The addition does not wrap around the modulus. This proves (2).

## The power in the journal question

The [display immediately before Open Problem 11](https://cs.uwaterloo.ca/journals/JIS/VOL28/Prunescu/prunescu3.pdf#page=7) would put $XU$ in (2). For nonzero $P$ of degree $k$, its factor $X^{d-k}\widetilde P(X)$ equals $XH$. That factor is appropriate in (3).

For a direct test take $t_n=1$ for even $n$ and $0$ otherwise. Then $P=1$, $Q=1-z^2$, $B=X^2-1$ and $H=X$. For every even $n\ge4$ and $c\ge2$,

$$
XU=X^{n+2}\equiv1\pmod{X^2-1},\qquad 1+c^{n/2}<X.
$$

The printed expression gives zero instead of one. This persists at arbitrarily large indices. Bases zero and one do not give valid positive divisors and moduli here.

## A self-contained source of the two digits

Here we verify (3) without analytic estimates. Write

$$
R=1+M+\sum_{i<d} t_i.
$$

Induction gives $t_j\le R^{j+1}$. Indeed each new term is bounded by $M$ times the largest preceding term. For each shift $m$ let $P_m=Q\sum_{i\ge0}t_{m+i}z^i$ and $H_m=X^{d-1}P_m(1/X)$. These are polynomials in $z$ and $X$, respectively. Thus $H_0=H$, and

$$
XH_m=t_mB+H_{m+1},\qquad
|H_m|\le d(M+1)R^{m+d}D.
\tag{6}
$$

The identity follows by separating $t_m$ from the series. The bound follows by expanding the $d$ possible coefficients of $P_m$, each bounded in absolute value by $(M+1)R^{m+d}$.

Take $X\ge2R$. Then $B>0$ by (5), and $H_m\ge0$ for all $m$. Otherwise (6) and integrality would give $H_{m+j}\le -X^j$ for all $j\ge0$, forcing $2^j\le d(M+1)R^{m+d}D$ for every $j$, which is impossible.

Iteration gives

$$
XU=B\sum_{i=0}^{n}t_iX^{n-i}+H_{n+1}.
$$

For a fixed $K\ge1$ set $A=KR+2Kd(M+1)R^{d+1}$. If $c\ge\max(2R,(A+1)R)$, then $A R^n<X$ for all $n\ge1$. Thus $Kt_n<X$, and

$$
0\le 2K H_{n+1}\le A R^n D<XD\le2B.
$$

Multiplication by $K$, division by $B$ and reduction modulo $X$ now extract $Kt_n$. Taking the maximum of the finitely many required thresholds gives one base threshold for the whole argument.

## Passing to integral coefficients

Suppose the original recurrence over a characteristic-zero field has order $r$. Its windows $W_m=(t_m,\ldots,t_{m+r-1})$ are in $\mathbb Z^r$. The ascending chain of subgroups spanned by successive initial windows stabilizes, since $\mathbb Z^r$ is Noetherian. Thus for some $d\ge1$ there are integers $b_j$ with $W_d=\sum_{j<d}b_j W_j$. The sequence

$$
t_{m+d}-\sum_{j<d} b_j t_{m+j}
$$

satisfies the original recurrence by linearity and vanishes for $0\le m<r$. Induction gives zero in the field everywhere, hence zero in the integers. Use $q_{d-j}=-b_j$.

For a signed integer sequence the same window argument and absolute-value estimate give $|t_n|<h^{n+1}$ for a sufficiently large positive integer $h$. As in [Remark 10 of the journal paper](https://cs.uwaterloo.ca/journals/JIS/VOL28/Prunescu/prunescu3.pdf#page=7), apply extraction to the nonnegative sequence $t_n+h^{n+1}$, whose generating function adds $h/(1-hz)$, and subtract $h^{n+1}$ afterwards. This last observation concerns a separate signed variant.
