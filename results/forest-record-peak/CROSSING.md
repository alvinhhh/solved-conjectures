# How the maximizing indices move

Let $R(n,k)$ be the [forest record numbers](README.md). For consecutive orders, the following conclusion holds even if a row has a tie.

**Theorem.** If $j$ maximizes row $n\ge1$ and $j'$ maximizes row $n+1$, then
$$
                       j\le j'\le j+1.
$$
Every positive integer is the **unique** maximizer at some order. For fixed $k\ge1$ the comparison of $R(n,k+1)$ with $R(n,k)$, for $n\ge k+1$, changes at most once from smaller to larger, with at most one equality. For $k\ge2$ both strict signs occur. A tie in one row forces unique peaks in both adjacent rows.

## An exact comparison

Use $D=\sum_{i\ge1}x^i/(i+1)$, $L=\sum_{i\ge1}x^i/i$ and $p=1/n$.
For $1\le k<n$ put
$$
 A=A_{n,k}=\frac{(1-pD)^{n-k-2}}{(1-x)^2}=\sum_{i\ge0}a_i x^i,
 \qquad Y=Y_k=(k-1)D+(k+1)L-DL=\sum_{i\ge1}y_i x^i.
$$
The exponent can be $-1$. The coefficients $a_i$ are positive through degree $k$. For $n\ge k+2$ this follows from the argument in [the strict log-concavity proof](CONCAVITY.md) applied at index $k+1$, which also shows that $a_i$ are nondecreasing and concave through degree $k$, starting at $a_{-1}=0$. For $n=k+1$ use the geometric series. Also
$$
 (i+1)y_i=k-1+(k+1)(1+1/i)-(H_{i-1}+H_i-1)>0
 \qquad (1\le i\le k),
$$
where $H_i=\sum_{r=1}^i1/r$. Here $[x^i]DL=(H_{i-1}+H_i-1)/(i+1)$ by partial fractions.

For the $P_k$ in [(1) of the coefficient proof](PROOF.md), let $\Delta=(1-kp)P_{k+1}-P_k$. Then
$$
 \frac{\Delta}{p a_k}
 = n-k(k+1)+\frac{[x^k]A Y}{a_k}=:F(n,k).                      \tag{1}
$$
This has the sign of $R(n,k+1)-R(n,k)$, including zero. To prove it, put $C=(1-pD)A$, $B=(1-x)C$. Subtracting the two coefficients gives
$$
 \Delta=[x^k]\{C+B(k-D)-p A(k+1-D)(k-D)\}.
$$
Use $[x^k]kB=[x^k]xB'$ and
$$
 xB'/B=D+p\,xD'\frac{k+1-D}{1-pD}, \qquad (1-x)xD'=L-D.
$$
Consequently $\Delta=[x^k] A(1-pD-p(k+1-D)(k-L))$, proving (1).

## A single crossing in the order

Fix $k$ and write $q=1/(n+1)$, $A'=A_{n+1,k}$ (the prime here denotes a new order), $V=A/A'$. Logarithmic differentiation gives
$$
 x\frac{d}{dx}\log V
  =(p-q)\frac{(k+2-D)xD'}{(1-pD)(1-qD)}.
$$
The coefficients of $xD'$ are nonnegative and increasing. Writing $h_k=H_{k+1}-1<k+2$, we have $[x^i]DxD'\le h_k[x^i]xD'$. Hence the displayed logarithmic derivative has nonnegative coefficients through degree $k$. So does $V$, by comparing coefficients in $xV'=V(x\,d\log V/dx)$ starting with $V(0)=1$.

Write $a'_i=[x^i]A'$, extended by zero to negative indices. This sequence is positive, nondecreasing and concave for $0\le i\le k$ with $a'_{-1}=0$, even when $n=k+1$. Thus it is log-concave. For $0\le i,r\le k$, multiplying its successive ratio inequalities yields
$$
                  a'_{k-i-r}\,a'_k\le a'_{k-r}\,a'_{k-i}.
$$
Sum against $[x^r]V\ge0$ to get $a_{k-i}/a_k\le a'_{k-i}/a'_k$. By (1),
$$
                         F(n+1,k)\ge F(n,k)+1.                  \tag{2}
$$
In particular a comparison can be tied for at most one order.

## Separation of consecutive crossings

Define
$$
 T_k=\sum_{i=1}^k [x^i]DL,\qquad
 c_k=k^2-2k h_k+T_k,\qquad E_k=\frac1{k+1}\sum_{i=1}^k i y_i.
$$
Since $\sum y_i$ through degree $k$ is $k(k+1)-c_k$, (1) yields
$$
 F(n,k)\le n-c_k\quad(n\ge k+1),\qquad
 F(n,k)\ge n-c_k-E_k\quad(n\ge k+2).                           \tag{3}
$$
The upper bound uses monotonicity of $a_i$, including the geometric case. For the lower one use $a_{k-i}/a_k\ge(k+1-i)/(k+1)$ by concavity from index $-1$.

We claim $c_{k+1}>c_k+E_k+1$ for $k\ge6$. Indeed
$$
 \sum_{i=1}^k i[x^i]DL
 =\sum_{a,b\ge1,\ a+b\le k}\left(\frac1b+\frac1{a+1}\right)-T_k
 = (2k+1)h_k-k-\frac{k}{k+1}-T_k.
$$
Thus $(k+1)E_k=2k^2+k+k/(k+1)-3k h_k+T_k$. Subtract and use
$T_{k+1}-T_k=(H_k+H_{k+1}-1)/(k+2)$ to obtain, for $m=k+1$,
$$
 c_{k+1}-c_k-E_k=
 h_k\left(1-\frac1m-\frac2{m(m+1)}\right)
 +\frac{(m-1)^2}{m^2(m+1)}-\frac{T_k}{m}.                    \tag{4}
$$
For $k\ge10$, $h_k\ge H_{11}-1>2$ and $T_k\le h_k H_k$.
The inequality $H_k+1+2/(k+2)\le(k+1)/2$ holds at ten and propagates by taking differences. This proves the claim for $k\ge10$. For $k=6,7,8,9$ the respective left sides of (4) are greater than $1,1.13,1.24,1.35$, by rational summation. Also $c_6>19$, so $c_k>k+1$ for $k\ge6$.

It follows that $F(n,k)\le0$ implies $F(n+1,k+1)<0$ for $k\ge6$. Indeed $n\le c_k+E_k$ by (3), or immediately if $n=k+1$. Thus $n+1<c_{k+1}$. For $1\le k\le5$ the first strictly positive comparisons are at orders
$$
                        2,\ 4,\ 7,\ 12,\ 17
$$
respectively, with the preceding comparison strictly negative whenever defined. The same transition for $k=6$ is at order $25$. These are exact evaluations by [the deletion recurrence](crossing_checks.py). They prove the implication also in the five small cases, by (2). This establishes
$$
               F(n,k)\le0\ \Longrightarrow\ F(n+1,k+1)<0.       \tag{5}
$$

## Consequences for modes

By positivity and strict log-concavity, a strict ascent at index $k$ places all maximizers above $k$, and a strict descent places them at most at $k$. If $j>1$ maximizes row $n$, apply (2) at $k=j-1$ to obtain a strict ascent in row $n+1$. If $j<n$, apply (5) at $k=j$ to obtain a strict descent at $j+1$ in row $n+1$. The omitted endpoint bounds follow from the range of the indices. This proves $j\le j'\le j+1$ for every choice of the two modes. If row $n$ has modes $j$ and $j+1$, the same conclusion in both directions forces the preceding row to have only $j$ and the next row only $j+1$.

For $k\ge7$ there is an integer $n$ strictly between $c_{k-1}+E_{k-1}$ and $c_k$. Equations (3) give $F(n,k-1)>0>F(n,k)$, so $k$ is the unique maximizer. For $k=1,\ldots,6$ the respective orders $1,2,4,7,12,17$ suffice. For $k\ge6$ we have $F(k+1,k)<0$ and $F(n,k)>0$ eventually by (3), completing the assertion about the signs.
