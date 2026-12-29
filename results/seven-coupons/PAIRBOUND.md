# Two disjoint pairs in the seven-coupon problem

Draw independent triples from a fixed law on the three-subsets of seven coupons. Let $F_k$ be the probability that some coupon remains unseen after $k$ draws. For comparison, draw a fixed triple with probability $x$ and each of the four triples in its complement with probability $w=(1-x)/4$. For $k\ge1$ its failure probability is
$$
 f_k(x)=(1-x)^k+4(x+w)^k-3x^k-4w^k.
$$
Indeed, success requires the fixed triple and at least two distinct complementary triples.

Fix disjoint pairs $P,Q$, and let $J$ be the remaining triple. Let $h$ be the mean inclusion probability of the four endpoints. A draw splits a pair if it contains exactly one endpoint. Put
$$
 S=\Pr(P\text{ split})+\Pr(Q\text{ split}),\qquad
 x=\min(3/7,\max(1/3,h)).
$$
Thus a draw splitting both pairs counts twice.

**Lemma.** For any choice of the law and pairs, the following comparisons hold.

1. If $S\le1/16$ or $h+S/2\le16/35$, then $F_k>f_k(x)$ for every integer $k\ge5$.
2. If $S\ge1/16$ and $h+S/4\le16/35$, then $F_k>5(4/7)^k>f_k(3/7)$ for every integer $k\ge13$.

All terminating decimals below are exact. The companion [pairbound.py](pairbound.py) checks the finite inequalities using rational arithmetic. Run `python3 -IB pairbound.py` with Python 3.10 or later.

## Two disjoint contributions to failure

Write $2d_R=\Pr(R\text{ split})$ for $R=P,Q$ and put
$$
 d=d_P+d_Q=S/2,\quad u=1-h,\quad v=4h/3,\quad H=16/35,\quad \delta=1/32.
$$
Here $u,v$ are the mean omission probabilities on the endpoints and on $J$, respectively, since $4u+3v=4$. Let $a,b,z$ denote the probabilities that a draw meets $J$ in zero, two, three points, respectively. Let $c$ be the probability of drawing one point from each of $P,Q,J$. Counting splits and selected endpoints gives
$$
 2d=a+b+2c,\qquad z=1-2h+(a-b)/2.
$$

### Missing a member of $J$

For every $k\ge5$, the probability that some member of $J$ is unseen is at least
$$
 C=3v^k-3(2h/3+d)^k. \tag{1}
$$
For $i\in J$ let $c_i,b_i$ be the masses of draws meeting $J$ in $\{i\},J\setminus\{i\}$ respectively. Put $U=\sum_i c_i=2h-(3a+b)/2$. The omission probabilities $p_i=a+U-c_i+b_i$ average to $v$. By inclusion-exclusion the probability in question is
$$
 \sum_i[p_i^k-(a+c_i)^k]+a^k. \tag{2}
$$

Suppose first that $c_i\ge b_i$ for all $i$. Use an auxiliary measure of total mass $a+U$, with mass $a+b$ on the empty set and $c_i-b_i$ on each singleton. This preserves all three omission masses. In (2) the joint omission masses $a+c_i$ become $a+b+c_i-b_i$, and $a$ becomes $a+b$. The failure mass in the auxiliary product is at most (2), since
$$
 \sum_i[(a+b+c_i-b_i)^k-(a+c_i)^k]
 \ge \sum_i[(a+b)^k-(a+b_i)^k]\ge(a+b)^k-a^k.
$$
The first inequality shifts each increment to the left. For the second, convexity maximizes $\sum_i(a+b_i)^k$ by concentrating $b$ in a single entry.

Equalizing the auxiliary singleton masses minimizes failure. Indeed, condition on the positions using either of two labels and on the other draws. Success requires both labels, whose chance of both occurring is maximized by equal weights. Averaging the largest and smallest of three masses reduces their range to at most half its previous value, so iteration gives equal masses in the limit. This applies after normalization, with zero total mass trivial. Thus (2) is at least
$$
 3v^k-3\big(a+b+(U-b)/3\big)^k+(a+b)^k\ge C
$$
because $a+b+(U-b)/3=2h/3+(a+b)/2\le2h/3+d$.

If some $c_i<b_i$, then $p_i>a+U\ge2h-d$. When $2h-d\le v$, (1) is nonpositive. Otherwise put $t=(2h-d)/v\in[1,3/2]$. By differentiation,
$$
 \min_{0\le t\le2}\big[t^k+3(2-t)^k\big]
 =\frac{2^k}{(1+3^{-1/(k-1)})^{k-1}}>3.
$$
This minimum is twice the reciprocal of the power mean of $1,1/3$ of order $1/(k-1)$, so it increases with $k$. At $k=5$ use $3^{-1/4}<4/5$. Since $(2-t)v=2h/3+d$, the single event of missing $i$ has probability greater than $C$.

### Missing an endpoint when the draw $J$ occurs

Let $g(t)=(z+t)^k-t^k$ for $t\ge0$. For $R=P,Q$ write $m_R$ for the mean omission probability on $R$ minus $z$. Its two endpoints are jointly omitted outside the draw $J$ with mass $m_R-d_R$. Write $m_P,m_Q$ in decreasing order as $m\pm r$, so
$$
 m=u-z=h-(a-b)/2\le h+d.
$$
For an endpoint with omission probability $z+t$, the probability it stays unseen and the draw $J$ occurs is $g(t)$. Inclusion-exclusion within each pair and convexity of $g$ give a lower bound $2g(m_R)-g(m_R-d_R)$ for that pair. If both pairs have an unseen endpoint, no draw contains a whole pair. This overlap costs at most $(z+b+c)^k=(1-2h+d)^k$.

These failures require a draw of $J$, whereas those in (1) preclude it. Consequently
$$
 F_k\ge C+T-(1-2h+d)^k,\qquad
 T=\sum_{R=P,Q}\big[2g(m_R)-g(m_R-d_R)\big]. \tag{3}
$$

## First comparison

Here $0\le d\le D=\max(\delta,H-h)$. We use
$$
 T\ge2g(m)+d\,g'((m-d)_+),\qquad t_+=\max(t,0). \tag{4}
$$
Indeed, each difference $g(m_R)-g(m_R-d_R)$ is the integral of $g'$ over an interval of length $d_R$ and midpoint at least $L=(m-r-d/2)_+$. Since $g'$ is increasing and convex, these differences sum to at least $d g'(L)$. The remaining excess over $2g(m)$ is
$$
 G=\int_0^r[g'(m+t)-g'(m-r+t)]\,dt
 \ge r[g'(m)-g'(m-r)]
$$
by monotonicity of $g''$. If $L\ge(m-d)_+$ this suffices. Otherwise we need to cover $d$ times the increment of $g'$ from $L$ to $(m-d)_+$. For $r\ge d$ this interval has length at most $r$ and ends at or before $m$, so the displayed bound suffices. For $r\le d$ it has length at most $(r-d/2)_+$ and ends at or before $m-r$. The required amount is then at most
$$
 d(r-d/2)_+g''(m-r)\le r^2g''(m-r)\le G.
$$
This proves (4).

Since $z+(m-d)_+\ge u-D$ and $(m-d)_+\le h$, (3) gives $F_k\ge B+C$ with
$$
 B=2u^k-2(h+d)^k+kd[(u-D)^{k-1}-h^{k-1}]-(1-2h+d)^k. \tag{5}
$$
We can also use $B$ alone since it bounds the failures with a draw of $J$.

Since some endpoint has omission probability at least $u$, for $h\le.23$ we have $F_k\ge u^k\ge.77^k>(2/3)^k+4(.5)^k$. For $h\ge1/2$, we have $d\le\delta$ and $h\le33/64$ by $z\ge0$. Thus (1) gives $F_k\ge3[(2/3)^k-.38^k]>5(4/7)^k$. Both numerical comparisons hold at 5 and persist by dividing by the largest base.

On $.23\le h\le1/2$, $B+C$ is concave in $d$ for fixed $h,D$, so it suffices to check $d=0,D$.

**Finite range.** For $5\le k\le19$ split the $h$ interval at
$$
 .23,\quad 1/3,\quad .40,\quad .41,\quad .42,\quad H-\delta,\quad 3/7,\quad 1/2.
$$
At either choice of $d$ all bases and multipliers in $B+C-f_k(x)$ are affine on each piece. For an affine base with endpoint values $X,Y$ its $k$th power has Bernstein coefficients $X^{k-i}Y^i$ at degree $k$. An affine multiplier with endpoint values $V,W$ times the $(k-1)$st power has coefficients
$$
 \frac{(k-i)V X^{k-1-i}Y^i+iW X^{k-i}Y^{i-1}}{k},
$$
omitting zero terms. All 2730 coefficients of the differences are strictly positive, which suffices since the Bernstein basis is nonnegative and sums to one.

**Remaining range.** Let $k\ge20$.

* For $h\le.30$ use $u^k\ge.70^k>(2/3)^k+4(.5)^k$.
* For $.30\le h\le.35$ use (5) alone. Its derivative term is nonnegative, $h+d\le H$, $1-2h+d\le H+.10$, and $f_k(x)\le u^k+4(.5125)^k$. It suffices that $.65^k>2H^k+(H+.10)^k+4(.5125)^k$.
* For $h\ge.45$ use (1) and $3[.60^k-.38^k]>5(4/7)^k$.

On $.35\le h\le.45$, Jensen gives
$$
 2u^k+3v^k\ge u^k+4(h+u/4)^k.
$$
At $d=0$ the loss from the left side in $B+C$ is at most $h^k[2+(6/7)^k+3(2/3)^k]<3h^k$. At $d=D$ the derivative term exceeds the entire loss, since
$$
 \frac{k}{32}(.51875^{k-1}-.45^{k-1})
 >2(.48125)^k+3(.35)^k+H^k.
$$
Here $u-D\ge.51875$, $h+D\le.48125$, $2h/3+D\le.35$ and $1-2h+D\le H$. Each numerical test holds at 20 and persists after division by the largest base.

Thus both endpoints give $B+C>f_k(h)$. On this interval $f_k(h)\ge f_k(x)$ as well. Indeed, for $3/7\le h\le.45$ write $y=h+u/4$. Then $y\ge u$, $h/y\le4/5$ and
$$
 f_k'(h)/k=3(y^{k-1}-h^{k-1})-u^{k-1}+(u/4)^{k-1}>0.
$$
This proves the first comparison.

## Second comparison

Here $\delta\le d\le2(H-h)$ and $k\ge13$. For $h\le.35$, one endpoint suffices since $.65^{13}>5(4/7)^{13}$. Hence take $.35\le h\le H-\delta/2$. In particular $h+d\le2H-h<u$.

We use a different estimate for $T$. For $p=k-1$ and $0\le s\le1$ put
$$
 A_p(s)=2\left(\frac{2}{1+[2-(1-s)^p]^{-1/(p-1)}}\right)^{p-1}.
$$
This is the minimum of $X^p+[2-(1-s)^p]Y^p$ over $X,Y\ge0$ with $X+Y=2$, by differentiation. It is increasing and concave in $s$, as an infimum of increasing concave functions. It is also nondecreasing in $p$, since it is twice the reciprocal of the power mean of $1$ and $1/[2-(1-s)^p]$ of order $1/(p-1)$, and both the second input and the order are nonincreasing.

Write $g(t)=\int_0^z k(t+y)^p\,dy$. At a fixed $y$ set $X=m+r+y$, $Y=m-r+y$. For $W,e\ge0$ the increment $I(W,e)=W^p-(W-e)_+^p$ increases in $W$ and is concave in $e$, with $I(W,0)=0$. Thus the two increments in the integrand for $T$, after division by $k$, sum to at least $I(Y,d_P)+I(Y,d_Q)\ge I(Y,d)$. The integrand divided by $k$ is therefore at least
$$
 X^p+2Y^p-(Y-d)_+^p
 \ge X^p+[2-(1-d/u)^p]Y^p
 \ge A_p(d/u)(m+y)^p.
$$
We used $Y\le u$ and $X+Y=2(m+y)$. Integrating gives $T\ge A_p(d/u)(u^k-m^k)$. Since $p\ge12$ and $m\le h+d$, (3) yields
$$
 F_k\ge A_{12}(d/u)[u^k-(h+d)^k]-(1-2h+d)^k+C. \tag{6}
$$
The product in (6) has nonnegative concave factors with opposite monotonicities in $d$. On any interval their product lies above the product of their chords, a concave quadratic with the same endpoint values. The other terms are concave as well. It suffices to test $d=\delta,2(H-h)$.

For each of these choices, split the $h$ interval at
$$
 .35,\quad .36,\quad .39,\quad .41,\quad .42,\quad .43,\quad H-\delta/2.
$$
On each piece let $s$ be the minimum of $d/u$, and $X,Y,Z$ the respective maxima of
$$
 (h+d)/u,\qquad (1-2h+d)/u,\qquad (2h/3+d)/u.
$$
These ratios of affine functions have endpoint extrema. All lie in $[0,1)$, and the twelve interval checks give
$$
 A_{12}(s)(1-X^{13})-Y^{13}-3Z^{13}>\beta,\qquad
 \beta=\begin{cases}
 9/4 & \text{on pieces ending at or below } .43,\\
 2 & \text{on the last piece}.
 \end{cases}
$$
For each check the program uses a positive rational $t$ with $t^{11}[2-(1-s)^{12}]\ge1$, so $2(2/(1+t))^{11}$ is a lower bound for $A_{12}(s)$. Dividing (6) by $u^k$ shows that the same tests suffice for all $k\ge13$. Hence $F_k>\beta u^k+3v^k$.

On the last piece $v\ge u$ and $(2u+3v)/5\ge4/7$, so Jensen suffices. On the other pieces, minimizing subject to $4u+3v=4$ gives
$$
 \frac{(9/4)u^k+3v^k}{(4/7)^k}
 \ge 7\left(\frac7{3+4(16/9)^{1/(k-1)}}\right)^{k-1}>5.
$$
Indeed the minimum occurs at $u/v=(16/9)^{1/(k-1)}$. The bound increases with $k$ by the weighted power mean inequality and exceeds 5 at 13 using $(16/9)^{1/12}<1.0492$. This proves the second comparison. $\square$
