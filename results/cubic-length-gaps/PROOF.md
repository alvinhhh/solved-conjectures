# An interval of accumulation points for cubic lengths

[Question and answer](README.md) · [Formal conclusion](../../lean/CubicGapAnswer.lean) · [Checks](verify.py)

Let $S=\langle 2,41\rangle$. Its elements are the even nonnegative integers and the odd integers at least $41$. Its atoms are exactly $2$ and $41$. A factorization of $x$ is a pair of nonnegative integers $(a,b)$ with $2a+41b=x$. Put $L(a,b)=(a^3+b^3)^{1/3}$. Let $\Delta_3(S)$ be the union, over $x\in S$, of the positive gaps between consecutive distinct values of $L$ in the fiber of $x$.

**Theorem.** Every real number in $(38,41)$ is an accumulation point of $\Delta_3(S)$. Also $39\in\Delta_3(S)$.

## A pair of consecutive lengths

Within a fiber, if $a<c$ and $b\le c$, then $L(a,b)<L(c,d)$. Indeed $41(b-d)=2(c-a)$, so
$$
 b^3-d^3\le3c^2(b-d)=\frac6{41}c^2(c-a)<c^2(c-a)\le c^3-a^3.
$$
When $a=c$ both pairs coincide.

Take integers $k\ge8$ and $0\le 2l\le k$. Consider the two factorizations
$$
 (k,l+2),\qquad(k+41,l)
$$
of $x=2k+41(l+2)$. Their lengths strictly increase by the comparison above. Any other factorization $(s,t)$ has $s\equiv k\pmod{41}$. If $s\le k$, then $t\le x/41\le k$ and its length is at most the first one. If $s\ge k+41$, its length is at least the second one. This proves adjacency among **all** factorizations. Thus
$$
 g(k,l)=L(k+41,l)-L(k,l+2)\in\Delta_3(S).
$$

## A continuum of limits

Fix $0\le r\le1/2$ and take $l=\lfloor kr\rfloor$. Write $U=L(k+41,l)$ and $V=L(k,l+2)$. Both $U/k$ and $V/k$ tend to $A=(1+r^3)^{1/3}$. Factoring the difference of cubes gives
$$
 g(k,l)=
 \frac{123-6(l/k)^2+5043/k-12l/k^2+68913/k^2}
 {(U/k)^2+(U/k)(V/k)+(V/k)^2}
 \longrightarrow f(r)=\frac{41-2r^2}{(1+r^3)^{2/3}}.
$$

The continuous function $f$ has $f(0)=41$ and $f(1/2)<38$, since $(26/25)^3<9/8$ and $38(26/25)^2>81/2$. The intermediate value theorem puts $(38,41)$ in the closure of $\Delta_3(S)$. Every point $y$ of that interval is an accumulation point. Indeed, each neighborhood of $y$ contains a nonempty open subinterval of $(y,41)$, which must meet $\Delta_3(S)$. This step avoids assuming that a converging sequence has distinct values.

## The three consequences

The fiber of $82$ consists only of $(0,2)$ and $(41,0)$, of lengths $2$ and $41$. Their gap $39$ therefore belongs to $\Delta_3(S)$ and is also an accumulation point. The number $79/2$ is another accumulation point. It is nonintegral, so cannot belong to $\Delta_\infty(S)$, where all lengths are integer maxima of the coordinates. These positive witnesses are unchanged if repeated lengths are included in the sorted list.
