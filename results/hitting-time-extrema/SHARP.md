# A sharp linear cutoff for the minimum

We retain the notation of [the directed edge recursion](ESCAPE.md). In particular $m=n-1+k$, $M=2m+1$, and $\varphi$ is the maximum of the directed hitting times.

**Theorem.** Let $m\ge12\,000\,000$ and $k\ge1$. If
$$
 5n>16(k-1),
$$
then the minimum of $\varphi$ is $2m+1$. Its unique minimizing graph is a star with $k$ pairwise disjoint edges added among its leaves. There are arbitrarily large examples with $5n=16(k-1)$ and $\varphi<2m+1$.

We first prove the sufficient bound. Its converse at equality is given by the [subdivision construction](SUBDIVISION.md). The size threshold is chosen for convenience.

Suppose $\varphi\le M$ and the minimum degree is at least two. In the notation of the directed recursion, put $\delta=1/10000$. We have $1/C_v\le1+\delta$ for every vertex, since $(128\log M+32)/M$ decreases here and $\log(24\,000\,001)<18$. Each path between successive branch vertices has length $1\le L\le4$, parameters $a,b$ at its two ends $v,u$ and incoming weights
$$
 q=\frac1{L+b},\qquad q'=\frac1{L+a},\qquad C_v=\frac1a+q,\qquad C_u=\frac1b+q'.
$$
For a path returning to the same vertex the two incidences are distinct. Throughout, every terminating decimal is exact.

## When the sum of the endpoint parameters is large

The estimates in [ESCAPE.md](ESCAPE.md) give $a,b<2$ and $a,b<8/5$ for $L\ge2$. We improve the latter to $a,b<3/2$. Suppose $a\ge3/2$. Then $C_v\le7/6$, and among the at least two other incidences of $v$ one has incoming weight $p=q_{wv}\le1/3$. By the fixed point equations
$$
 \frac{p}{1-p}=C_w-q_{vw}
 \ge\frac1{1+C_v-p}-\delta .
$$
This is impossible. Indeed $p(2+C_v-p)\le(1/3)(2+7/6-1/3)=17/18$, whereas the inequality gives a lower bound $1-\delta(1-p)(1+C_v-p)>17/18$.

Call a branch vertex **middle** when $1.83\le C_v\le2.08$. We claim that
$$
 L+a+b\ge 4.2\ \Longrightarrow\
 L=3 \text{ and both ends are middle}. \tag{1}
$$
For $L=1$, either one parameter is less than one and the sum is below three, or both are less than $8/5$ by the branch estimate of ESCAPE. For $L=2$, (4) there gives $ab\le1+\delta(2+a+b)<1.001$. If $a+b\ge2.2$, the two parameters, each below $1.5$, have product at least $1.5(2.2-1.5)=1.05$, impossible. For $L=4$, (4) in the middle gives $a+b\le4\delta/(1-\delta)<0.001$. Neither end is middle in this case.

For $L=3$, the two internal positions give
$$
 a(1+b),\ b(1+a) \le 1+\delta(3+a+b)<1.001 . \tag{2}
$$
Whenever $C_v\le2.08$ on such a path, we have $a>0.538$ from $q\ge1/4.5$. Hence $b<0.651$ by (2), so $q>1/3.651$ and $a>0.552$. Consequently
$$
 C_u>\frac{1+a}{1.001}+\frac1{3+a}>1.83 ,
$$
by monotonicity and substitution of $0.552$. In particular any nonmiddle neighbor along a length-three path from a middle vertex must have $C_u>2.08$.

If also $a+b\ge1.2$, take $a\le b$. Then $a>0.556$, since otherwise $b(1+a)\ge(1.2-a)(1+a)\ge0.644\cdot1.556>1.001$ by concavity. As $b\ge0.6$,
$$
 C_v<1/0.556+1/3.6<2.08,\qquad C_u\le1/0.6+1/3<2.08 .
$$
The preceding observation gives the two lower bounds and proves (1).

## Sharing the path weights

Give each path a total weight of $2(21-5L)$. We distribute this among the two ends so that every branch vertex receives at least 42.

* Each nonmiddle endpoint $v$ receives $42q/C_v=42a/(L+a+b)$. If both ends are nonmiddle this uses strictly less than the total by (1), since $42(a+b)/(L+a+b)<2(21-5L)$ is equivalent to $L+a+b<4.2$.
* If both ends are middle, split equally, giving $21-5L$ to each.
* If just $v$ is middle, give $v$ the remainder after the share at $u$. This is
  $$
   W=2(21-5L)-42\frac{1-Lq}{1+aq} . \tag{3}
  $$

Nonmiddle vertices receive exactly 42. For a middle endpoint write $W$ for its share and $z=\max(q-0.282,0)$. We verify
$$
 W\ge6+30z,\qquad W\ge\min(12,6+44z). \tag{4}
$$
When both ends are middle, $L=1,2,3$ and respectively $q<0.61,0.39,0.282$. To see these bounds, start from $b>0.48$ and $q<1/(L+0.48)$. By $1/a=C_v-q$ this gives $a<0.87,0.71,0.65$, respectively. Substitute into $1/b=C_u-1/(L+a)$ and $q=1/(L+b)$. The bounds on $q$ now give (4) for the equal shares $16,11,6$.

If just $v$ is middle, use these ranges in (3).

| $L$ | Lower bound $q_0$ on $q$ | Upper bound on $q$ | Lower bound $a_0$ on $a$ |
|---|---|---|---|
| 1 | $1/3$ | $1$ | $0.57$ |
| 2 | $2/7$ | $1/2$ | $0.55$ |
| 3 | $0.279$ | $1/3$ | $0.54$ |

The first two ranges follow from the upper bounds on $b$. For $L=3$, $C_u>2.08$ gives $1/b>2.08-1/3$, hence $q>0.279$. In all cases $a\ge1/(2.08-q_0)>a_0$.

Replacing $a$ by $a_0$ in (3) gives a lower bound, increasing and concave in $q$. It suffices to compare with the piecewise linear right sides in (4) at the endpoints and the two possible breakpoints $0.282$ and $0.282+6/44$ within range. For completeness the following are lower bounds rounded down to hundredths for the resulting expression, in order of increasing $q$.

| $L$ | at $q_0$ | at $0.282$ | at $0.282+6/44$ | at $1/L$ |
|---|---|---|---|---|
| 1 | $8.47$ | | $12.27$ | $32$ |
| 2 | $6.44$ | | $16.42$ | $22$ |
| 3 | $6.05$ | $6.38$ | | $12$ |

These imply (4). If a middle vertex has degree $d\ge7$, six units per incidence suffice. If $d\le5$, the first bound of (4) gives at least $6d+30(1.83-0.282d)\ge42.6$. At degree six, one share of at least 12 suffices with the other five shares of at least six. Otherwise the second bound gives at least $36+44(1.83-6\cdot0.282)=42.072$.

If $B$ is the set of branch vertices and $P$ is the number of paths then $P-|B|=m-n=k-1$ and the lengths sum to $m$. The total weight bound gives
$$
 42|B|\le42P-10m,\qquad 5n\le16(k-1).
$$
This proves the desired contrapositive. If $5n>16(k-1)$, the graph must have a leaf. The [leaf argument](MINIMUM.md) completes the proof since $n\ge2k+2$ under the stated hypotheses.
