# An explicit rounding window

Put $s=\sqrt n$, $L=\log s$, $U=s+L+\gamma$ and
$$
 \varepsilon(s)=2(17+3L)(26+L)/s.
$$
For every $n\ge1$ and every maximizing index $j$,
$$
 U-1-\varepsilon(s)<j<U+\varepsilon(s).                         \tag{1}
$$
Equivalently $j=\lfloor U+\eta\rfloor$ for some $|\eta|<\varepsilon(s)$. In particular the error inside the floor is $O((\log s)^2/s)$. The constants are chosen for a uniform elementary proof. The [rational bounds](FINITE.md) are generally much tighter.

Write $h_i=H_{i+1}-1$, $k=j-1$, $a=h_k$, $b=h_j$ and
$E=(2+3b)(1+b+j(j+1)/n)$. By the two finite bounds,
$$
 (k-a)^2\le s^2+a+a^2,\qquad s^2\le(j-b)^2+E.
$$
All the bases are nonnegative, so factoring the differences gives
$$
 s(k-a-s)\le a+a^2,\qquad s(s-j+b)\le E.                        \tag{2}
$$
For $k\ge4$ we have $a\le k/3$ by induction starting with $h_4=77/60$. Hence $s^2\ge k^2-(2k+1)a\ge k^2/4$. If $k<4$ then $j\le4$, so in all cases $j\le4s$ and $j(j+1)/n\le20$.

The two harmonic comparisons
$$
 \log(i+1)+\gamma-1<h_i<\log(i+2)+\gamma-1
$$
follow by bounding Euler's constant by its strict upper and lower sequences. Throughout, $y(\log x-\log y)\le x-y$ for $x,y>0$. In particular $b<\log(j+2)\le L+5$, since $j\le4s$ and $s\ge1$. Thus $E\le(17+3L)(26+L)$.

For the upper bound in (1), use the harmonic comparison at $k$ and then (2):
$$
 s(j-U)< a+a^2+j+1-s\le2+3a+2a^2\le2E.
$$
Indeed $j+1-s=2+a+(k-a-s)\le2+2a+a^2$ and $0\le a\le b$.

For the lower bound, $\log s-\log(j+1)\le(s-j-1)/(j+1)\le E/s$ by (2). Hence
$$
 s(U-1-j)<s(s-j+b)+s(\log s-\log(j+1))\le 2E .
$$
This proves (1). The open interval $(-\varepsilon,\varepsilon)$ intersects $[j-U,j+1-U)$ by (1), giving the claimed choice of $\eta$. Equality of adjacent row entries is not ruled out when the window crosses an integer.
