# A divisibility obstruction to ties of neighboring forest record counts

The [crossing bounds](CROSSING.md) leave only a short interval of possible orders for each pair of neighboring indices. In this interval an equality would force prime powers dividing the order to satisfy a family of congruences.

**Results.** There are no ties $R(n,k)=R(n,k+1)$ with $1\le k\le10015$, for any order $n>k$. In particular no order through $10^8$ admits a tie. The finite part has two independent implementations, [recursive enumeration](sieve.py) and [meet-in-the-middle enumeration](PARALLEL.md). Also, for all sufficiently large orders, a tie requires **at least five distinct prime factors of $n$**, and every prime power dividing $n$ is $O(n^{1/4}\sqrt{\log n})$. These conditions do not settle unrestricted uniqueness.

## The test

Put $K=k+1$, $M=2K$ and suppose $n\ge M$. For every $p^a\parallel n$ except $p^a=3$, a tie requires some $1\le i\le K+1$ with
$$
 p^{E(p,a,i)}\mid n-M+i,
$$
where
$$
E(p,a,i)=
\begin{cases}
 2a+(i-1)(a-1)+\max(0,\lfloor(i-2)/2\rfloor),&p=2,\\
 (i+1)(a-1)-\lfloor(i-1)/2\rfloor,&p=3,\\
 (i+1)a-\left\lfloor\dfrac{i+1}{p-2}+\dfrac{i-1}{p-1}\right\rfloor,&p\ge5.
\end{cases}                                                     \tag{1}
$$
In particular, writing $b=p^a$ for $p\ne3$ and $b=3^{a-1}$ for $p=3$, we have $b^2\mid n-M+i$ and $b\mid M-i$. Moreover $p^a\parallel M-i$ except when $p^a=9$, in which case $9\mid M-i$.

## Proof of the test

Write $(x)_j=x(x-1)\cdots(x-j+1)$ and $D(x)=\sum_{j\ge1}x^j/(j+1)$. As in [PROOF.md](PROOF.md), use $F(v,t)=e^{-vD(tv)}/(1-tv)$ with $v=ze^v$. Substituting $z=ve^{-v}$ in the coefficient residue gives
$$
 R(n,u)= n![v^nt^u]\,(1-v)e^{nv}F(v,t)
 =\sum_{j=0}^u\frac{(-1)^j}{j!}(n)_{u+j}n^{n-u-j-1}(u+j)
 [x^u]\frac{D(x)^j}{1-x}.                                    \tag{2}
$$
Indeed the coefficient of $v^{n-u-j}$ in $(1-v)e^{nv}$ is $(u+j)n^{n-u-j-1}/(n-u-j)!$. Here $n\ge2u$.

Let $H=2D/x$, $Q_r=\prod_{i=1}^r(n-M+i)$, $Q_0=1$. For $1\le d\le K+1$ define
$$
 S_d=2^{d-1}(K-1)_{d-1}[x^d]\frac{H^{K-d}}{1-x}
  +2^{d-2}(K-1)_{d-2}[x^{d-2}]\frac{H^{K+1-d}}{1-x},
$$
omitting the first term at $d=K+1$ and the second at $d=1$. Set $S_{K+2}=0$.
Divide $R(n,K)-R(n,K-1)$ by the nonzero $j=K$ term of $R(n,K)$ in (2). Group terms by $d=M-u-j$. The two summands in $S_d$ come respectively from $j=K-d$ and $j=K+1-d$. The normalized difference is
$$
 1+\sum_{d=1}^{K+1}(-1)^d(M-d)\frac{n^d S_d}{Q_d}
 =1+n S_1+\sum_{r=1}^{K+1}(-1)^r\frac{n^{r+1}(S_r+S_{r+1})}{Q_r},   \tag{3}
$$
using $M-d=n-(n-M+d)$. The rearrangement retains one extra power of $n$ at every denominator. Since $S_1=(2K+1)/3$, the initial $1+n S_1$ has $p$-adic valuation zero for all primes under consideration.

Write $v_p(0)=+\infty$. For $p$ odd, $v_p([x^j]H)\ge-j/(p-2)$ since $p^t\ge2+t(p-2)$ for $t\ge1$. Thus $v_p(S_r+S_{r+1})\ge-(r+1)/(p-2)$ by multiplying the series. For $p=2$, $v_2(2/(j+2))\ge-\lfloor j/2\rfloor$. Including the powers of two in $S_d$ gives $v_2(S_d)\ge\max(0,\lfloor(d-2)/2\rfloor)$, also valid at $d=1$. This bound holds for $S_r+S_{r+1}$ at $d=r$.

If (3) vanishes, some term of the sum has valuation at most zero. Choose such an $r$ and let $i\le r$ maximize $e=v_p(n-M+i)$. Then
$$
 (r+1)a+v_p(S_r+S_{r+1})\le v_p(Q_r)\le e+v_p((r-1)!)\le e+\frac{r-1}{p-1}.
$$
Indeed after deleting a multiple of highest valuation, at most $\lfloor(r-1)/p^t\rfloor$ multiples of $p^t$ remain for every $t$. Substitution and integer rounding give $e\ge E(p,a,r)$. Each bound is nondecreasing in $r$ (for $p\ge5$ the slope of the quantity inside the floor is less than one), so $e\ge E(p,a,i)$. At $i=1$, the bounds are $2a$ for $p\ne3$ and $2(a-1)$ for $p=3$. This proves all stated divisibilities.

## Consequences

The comparison formula and bounds in CROSSING.md give at any tie
$$
 k^2-2k(H_{k+1}-1)\le c_k\le n<k(k+1),                         \tag{4}
$$
where $H_j$ now denotes a harmonic number. For $k\ge6$, $c_k>2k+2$ since $c_6>19$ and
$c_{k+1}-c_k\ge2k+1-2(H_{k+1}-1)-2(k+1)/(k+2)>2$ by $H_{k+1}-1\le k/2$.

Assign each prime under consideration to one witness $i$ from (1), and let $q_i$ be the product of the corresponding $b$'s. Thus $\prod_i q_i=n/\gcd(n,3)$. For $i=1,2$, $q_i^2$ divides
$$
 (M-i)^2-4(n-M+i).
$$
This is positive by (4), and $O(k\log k)$ by the lower bound in (4). Hence $q_1,q_2=O(\sqrt{k\log k})$. For $i=3$, (1) gives $q_3^4\mid 420(n-M+3)$, as the only possible losses from $4v_p(b)$ are at most two powers of 2 and one each of 3, 5 and 7. For every $i\ge4$, monotonicity and (1) at 4 give $q_i^5\mid 2100(n-M+i)$, allowing losses of two powers of 2, one of 3, two of 5 and one of 7. Thus $q_3=O(k^{1/2})$ and $q_i=O(k^{2/5})$ uniformly for $i\ge4$.

This proves the prime-power bound since $n\sim k^2$ at any ties tending to infinity. If at most four groups were nonempty then $n\le 3\prod q_i=O(k^{19/10}\log k)=o(k^2)$, a contradiction. Hence at least five distinct primes are needed for all sufficiently large ties.

## Reproducible finite check

Run `python3 -IB sieve.py`. For $k\le5$ the script evaluates [Theorem 4.4](https://arxiv.org/html/2510.12536v1#S4) directly through $n=k(k+1)$. For $6\le k\le10015$, the integers in (4) lie in
$$
 \max(2k+2,k^2-2k\lfloor\log_2(k+1)\rfloor)\le n\le k(k+1)-1,
$$
using dyadic blocks for $H_{k+1}-1$. By (1), $E(p,a,i)\ge i/3$ and $n-M+i<n$. It suffices to try $i\le3$ times the bit length of the upper endpoint. Factor each $M-i$, retaining only the prime powers in the test. For $p=3$, allow a single 3 without a test, and when $9\mid M-i$ allow both 9 and the exact power dividing $M-i$. Enumerate products using at most one option per prime. Skip a branch when even its maximal completion falls short of the interval or its partial product already exceeds the interval. Check the congruence for at least one witness per selected power. The script counts 1,264,758,794 pairs in the broad intervals, 4,052 products reaching the congruence check, and zero survivors. The first positive comparisons for $k=1,\ldots,5$ occur at $2,4,7,12,17$, with no equality.

For $k\ge10016$, $k^2-2k(H_{k+1}-1)$ is increasing by direct subtraction using $H_{k+1}-1\le k/2$. At 10016 the dyadic bound already gives $100059840>10^8$, proving the asserted row coverage.

The same script also compares (3) after restoring scale to the original Theorem 4.4 in 441 cases through order 44, including $n=M$. It also compares product enumeration with direct trial division and a full search of witness indices for 18,860 pairs through $k=60$. These are checks of the formulas and enumeration, separate from the proof.
