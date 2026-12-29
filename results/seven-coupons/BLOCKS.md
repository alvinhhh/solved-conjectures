# A large joint omission of three points

Consider iid draws of triples from seven coupons. Represent a draw by its **omitted four-set** and multiply the law by $U=7/4$, so the seven omission marginals sum to seven. Let $w$ be the largest mass of omitting three specified coupons together. Write $F$ for the product mass of failure in $n$ draws, so the failure probability is $F/U^n$.

**First comparison.** If $.80\le w\le .93$, then $F>5$ for every integer $n\ge13$. In particular one balanced law beats the input strictly at all these horizons. Draw any fixed triple with probability $3/7$ and each of the four triples disjoint from it with probability $1/7$. Its failure mass is
$$
 B_n=5-3(3/4)^n-4(1/4)^n,
$$
since success requires the fixed triple and at least two distinct other triples.

No restriction on support, split probabilities or pair masses is needed. All decimals are exact. The [scalar checks](blocks.py) use only rational arithmetic.

## Two estimates on the blocks

Let $A$ attain $w$, with complement $D$. Let $u$ and $v=U-3u/4$ be the mean omission marginals in A and D. Write $y$ for the mass of omitting exactly D. If $s_i$ is the mass of omitting exactly i members of A for $i=1,2$, then
$$
 s_1+2s_2=3(u-w),\qquad s_1+s_2=U-w-y.
$$
Consequently
$$
 U+2w-3u\le y\le U+w/2-3u/2,\qquad v-y\le9u/4-2w.
$$

Let $X,Y$ count the coupons in A and D omitted throughout the n draws. Put $F_A=\int\mathbf{1}_{X>0}$ and $E=\int(Y-1)_+$, integrating against product mass. Then
$$
\begin{aligned}
 F&\ge F_A+4[v^n-(v-y)^n]-E,\\
 E&\le\min\{2(U-w)^n+y^n,\ (U-w)^n+w^n+\max(y,2U-3u)^n\}.
\end{aligned}\tag{1}
$$
Indeed on $X=0$ use $\mathbf{1}_{Y>0}=Y-(Y-1)_+$. The event $X>0$ excludes every draw omitting exactly D. Hence its contribution to $\int Y$ is at most $\sum_{j\in D}(p_j-y)^n$, where $p_j$ is the omission marginal of j. Apply Jensen to $p^n-(p-y)^n$ on $p\ge y$.

For $Y\ge2$ no draw can omit all A, and $Y=4$ requires every draw to omit D. This gives the first bound on E. For the second, let $y+r_j$ be the mass of omitting $D\setminus\{j\}$. Then $0\le r_j\le w-y$ and $\sum r_j=s_1$. Counting $Y=2,3,4$ gives
$$
 E\le(U-w)^n+\sum_{j\in D}(y+r_j)^n-2y^n.
$$
By convexity the sum can only increase if we concentrate up to $w-y$ of the increments on one entry and place any remainder on a second, relaxing the latter cap. In fact this two-entry vector majorizes the original one, since its larger entry is at least the original largest and its first two sum to the entire budget. The last two terms are therefore bounded by $w^n+y^n$ if $s_1\le w-y$ and by $w^n+(2y+s_1-w)^n$ otherwise. Now $2y+s_1-w=2U-3u$.

Our second estimate is
$$
 F_A\ge c u^n-Cw^n,\qquad c=1.88,\quad C=1.285. \tag{2}
$$
Label the pair omission masses in A as $w+a,w+b,w+d$ on $12,13,23$, with a largest. The loss from $(p_1^n+p_2^n)/2+p_3^n$ to $F_A$ is at most the average over $e=b,d$ of
$$
 3(w+e)^n-(w+2e)^n-w^n.
$$
Indeed use inclusion-exclusion, $p_1\ge w+a+b$, $p_2\ge w+a+d$, and
$(w+a+e)^n-(w+a)^n\ge(w+2e)^n-(w+e)^n$.
For $w>0$ the displayed expression has its maximum at $(w+2e)/(w+e)=(3/2)^{1/(n-1)}$, by differentiation. Thus the loss is at most $C_n w^n$, and Hölder bounds the weighted sum below by $c_n u^n$, where for $t=n-1$
$$
 C_n=\tfrac32(2-(3/2)^{1/t})^{-t}-1,\qquad
 c_n=3\left(\frac3{2\cdot2^{1/t}+1}\right)^t.
$$
The functions $-\log(2-(3/2)^s)$ and $\log((2\cdot2^s+1)/3)$ are convex on $[0,1/12]$ and vanish at zero. Dividing either by s gives a nondecreasing function, so $C_n\le C_{13}<C$ and $c_n\ge c_{13}>c$. The last comparisons use $2^{1/12}<1.05947$ and $(3/2)^{1/12}<1.0344$.

## Joint mass from .80 through .93

For $u\le.90$, we have $v\ge1.075$, $v-y\le.425$, and $E\le3(U-w)^n$. Thus (1) gives
$$
 F\ge4(1.075)^{13}-4(.425)^{13}-3(.95)^{13}>8.
$$

For $.90\le u\le1$, both $y$ and $2U-3u$ are at most w. By (1), with $b=U-w$,
$$
 Cw^n+E\le Cw^{13}+\min\{b^{13}+2w^{13},\ 3b^{13}\}<.756. \tag{3}
$$
For $u\ge1$, both $y$ and $2U-3u$ are at most $.25+w/2$. In this case
$$
 Cw^n+E\le Cw^{13}+b^{13}+\min(w,b)^{13}+(.25+w/2)^{13}<.665. \tag{4}
$$
All bases used to reduce these costs to exponent 13 are below one. Both right sides are convex in w on either side of $w=b$. Thus the three substitutions $.80,.875,.93$ verify each bound.

On $.90\le u\le1$ the sum $cu^n+4v^n$ is decreasing in u since $c<3$ and $u\le v$. From (1)–(3),
$$
 F\ge c+4-.756-4(.65)^{13}>5.
$$

It remains to consider $u\ge1$. Put $x=u^{n/13}$ and $M=1.132$. If $x\ge M$, then $F\ge u^n\ge M^{13}>5$ by taking one coupon of marginal at least u. Otherwise $1\le u\le x\le M$. Jensen applied to $3u+4v=7$ gives $v^{n/13}\ge U-3x/4$, while $v-y\le9x/4-1.60<1$. By (1), (2), and (4),
$$
 F\ge\Phi(x)-.665,\qquad
 \Phi(x)=c x^{13}+4(U-3x/4)^{13}-4(9x/4-1.60)^{13}.
$$

A single tangent suffices. On $[1,M]$,
$$
 \frac{\Phi''(x)}{156x^{11}}
 =c+\frac94(U/x-3/4)^{11}-\frac{81}4(9/4-1.60/x)^{11}
$$
is decreasing. Thus $\Phi'$ is nondecreasing and then nonincreasing, allowing either part to be empty. At $a=1.025$ we have $\Phi'(a)<0<\Phi'(M)$. It follows that $\Phi'(x)\le\Phi'(a)$ to the left of a and $\Phi'(x)\ge\Phi'(a)$ to its right. Hence
$$
 \Phi(x)\ge\Phi(a)+\Phi'(a)(x-a)\ge\Phi(a)+\Phi'(a)(M-a)>5.674.
$$
Consequently $F>5.009$ on this last range, completing the proof.

## Joint mass at least .93

**Second comparison.** Suppose $w\ge.93$, $n\ge13$ and the mass $s_A$ of draws omitting exactly one or two members of $A$ satisfies $7s_A\ge 2u$. Then $F>B_n$, where
$$
 B_n=5-3(3/4)^n-4(1/4)^n.
$$
Both $s_A$ and $u$ here use the scaled law. In particular, multiplying the split condition in probability units by $U$ gives exactly this hypothesis.

Put $m=\max_i p_i$. We can assume $m^n<5$ since otherwise $F\ge m^n\ge5$. Let $M=1.132$ and $H=.93$, so $m<M$.

The average across the triple of the missing indicators receives at least $s_A/3$ from split draws, so $w\le u-s_A/3\le19u/21$. Using the first excess bound of (1) and the lower bound (2) above gives
$$
 F\ge c_N u^n+4v^n-3(7/4-H)^N-4(9M/4-2H)^N,
 \qquad c_N=1.88-1.285(19/21)^N,
$$
where $N=13$ for $n=13$ and $N=14$ thereafter. Indeed $v-y\le9u/4-2w$, $y\le 7/4-w$ and $u\le M$.

Set $x=u^{n/N}$. We have $0\le x\le M$ by $m^n<5$. Jensen on the seven means with multiplicities three and four gives $v^{n/N}\ge7/4-3x/4$. On $[0,M]$, take the tangent to the convex function
$$
 c_N x^N+4(7/4-3x/4)^N
$$
at $x=1.032$ for $N=13$, or $x=1.02874$ for $N=14$. Subtract the displayed costs from the smaller endpoint value of the tangent. Exact rational arithmetic in [blocks.py](blocks.py) gives a result greater than $B_{13}$ and $5$, respectively. This is strict comparison with balance throughout.
