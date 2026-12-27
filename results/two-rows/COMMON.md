# Four voter types and three shift-minimal winning profiles simultaneously

**Theorem.** For every integer $m\ge3$ there is a roughly weighted complete simple game with exactly four intrinsic desirability classes, exactly three shift-minimal winning profiles, and nonempty ordinary trade lengths precisely $m\mathbb Z_{>0}$. It uses $4m-4$ voters for $m\ge4$ and 14 for $m=3$.

A rough representation puts all winners at or above a quota and all losers at or below it. At the quota one may specify the outcomes separately. The [extension to $r\ge4$](MORE.md) keeps the voter type count fixed.

## Construction

Work with omissions. The idea is to put one third-class voter in the short winning omission $E$. Its expensive first-class voters together with that one voter make up exactly the price gap for one fewer top-two voter than in $C$. In the longer omissions, one upgrade from the second to the first class pays for replacing several third-class voters by fourth-class voters. This yields the same trade without a separate singleton class.

Set

$$
 h=m-2,\qquad p=\begin{cases}1&m\ge4,\\2&m=3,\end{cases}
 \qquad k=p(m-1),\qquad M=ph+1=k+1-p,\qquad L=(k-1)M-p.
$$

The choice $p=2$ at $m=3$ keeps the third row distinct. The parameters satisfy

$$
 k>p+1,\qquad M>p,\qquad (k-2)M>2p.
$$

Indeed for $m\ge4$ one has $k=M\ge3$, and for $m=3$ one has $(p,k,M)=(2,4,3)$.

In order from strongest to weakest, use capacities, prices and omitted threshold

$$
 n=(h,k,k+1,k),\qquad
 w=(L+M+p,L+M,L+1,L),\qquad T=k(L+M).
$$

An omitted profile $q=(z,b,c,a)$ represents the coalition $n-q$. The coalition wins if $w\cdot q<T$ and loses if $w\cdot q>T$. At equality use the following table.

| Omission | $z$ | $b$ | $c$ | $a$ | Coalition |
|---|---:|---:|---:|---:|---|
| $E$ | $h$ | $k-1-h$ | 1 | 0 | wins |
| $A$ | 0 | 1 | $p$ | $k-p$ | wins |
| $C$ | 0 | $k$ | 0 | 0 | loses |
| $D$ | 1 | 0 | 0 | $k$ | loses |
| $B$ | 0 | 0 | $k+1$ | 0 | loses |

The actual rough quota is $w\cdot n-T$. It lies strictly between zero and $w\cdot n$ since $C$ is a nonempty proper omission. All prices are positive and strictly decreasing. Adding a voter or upgrading one strictly reduces the omitted price, so the game is monotone and complete. Voters within each class are interchangeable. The winner $n-A$ contains a voter in each of the first three classes and omits at least one in each of the last three. Each adjacent downgrade from this coalition loses strictly. Thus all four classes are intrinsic.

## Exhaustion of ties and rows

Write $N=z+b+c+a$ and $S=z+b$. The omitted price is $LN+MS+pz+c$. An omission dominates another if every prefix sum is at least the corresponding one. Complementation reverses this order. Hence the desired rows are complements of the maximal omissions giving victory.

* If $N\le k-1$, every omission is dominated by $E$, whose prefixes are $(h,k-1,k,k)$. Such a proper domination gives a strict price inequality because all successive price drops and the last price are positive.
* If $N=k$ and $S\le k-1$, again $E$ dominates, with equality of prices only at $E$. If $S=k$, the excess over $T$ is $pz\ge0$, with equality only at $C$. None of these latter omissions gives victory.
* If $N=k+1$, the excess is $M(S-1)+pz+c-p$. For $S\ge2$ this is positive. For $S=1$ a lone first-class voter gives excess $c$, with equality at $D$, so never gives victory. A lone second-class voter gives excess $c-p$, with equality at $A$, and gives victory exactly when $c\le p$. All such omissions are dominated by $A$. For $S=0$ the excess is $c-(k+1)$, with equality at $B$, so victory occurs exactly when $c\le k$. These omissions are dominated by $X=(0,0,k,1)$, which itself gives victory.
* If $N\ge k+2$, the excess is at least $2L-kM=(k-2)M-2p>0$.

This proves the tie table is exhaustive. The three maximal omissions giving victory have prefixes

$$
 E:(h,k-1,k,k),\qquad A:(0,1,p+1,k+1),\qquad X:(0,0,k,k+1).
$$

They are pairwise incomparable by $h>0$ and $k>p+1$. The shift-minimal winning profiles themselves are therefore

$$
 (0,h+1,k,k),\qquad (h,k-1,k+1-p,p),\qquad (h,k,1,k-1).
$$

## Ordinary trades

An ordinary trade balances individual incidences and uses equally many coalitions on each side. The omissions also balance individually. Their total prices are equal, so all omissions must lie on the threshold. Use lower-case multiplicities $e,u,v,d,f$ for $E,A,C,D,B$ respectively. Balancing the number of omissions and their total sizes forces $e=v$, since only $E,C$ have size $k$ and all others have size $k+1$. Balancing first-class counts gives $d=he$. The second-class counts give

$$
 (k-1-h)e+u=kv,\qquad\text{hence}\quad u=(h+1)e.
$$

Equal lengths now give $f=e$. Conversely direct substitution gives

$$
 (m-1)A+E=B+C+(m-2)D.
$$

Thus every nonempty trade has length a positive multiple of $m$.

For each class separately, list its voters cyclically. On each side of the identity start at the same voter and use consecutive blocks of the specified omission sizes, continuing through the list across coalitions. Each block has size at most the class capacity, so no voter occurs twice in one omission. Equal total block lengths give each voter equal omission counts. Taking complements yields an ordinary trade of length $m$, and repetition realizes every positive multiple.

## Uniform alternative

Taking $p=2$ for all $m\ge3$ also satisfies the three parameter inequalities and gives the same proof with $7m-7$ voters. This removes the case split if a single formula is preferred.

## Relation to the five-type construction

The circuit of five tied points for $p=1$ is a projection of the one in [s66lem, Theorem A](https://github.com/Okidoki9903/unsolved-science/blob/0ffa5535b675677d2d66b45827fe9b9a8aa14ffd/submissions/solutions/ARXC-30163/artifacts/s66lem-freixas-kurz-section-8-trade-robustness-theorems/SOLUTION.md). Use parameter $h=m-2$, so $k=h+1$, and set

$$
 F(x_1,x_2,x_3,x_4,x_5)=(x_1,x_2,x_3+x_5,x_4).
$$

The old capacities $(h,k,k,k,1)$ map to $n$. The old tied profiles $a_1,a_2,a_3,b_1,b_2$ map respectively to $B,C,D,A,E$, with the two sides reversed in our omission convention. This explains the coefficients in the relation. The old game does not descend under $F$. For example, $(0,0,k,1,0)$ and $(0,0,k-1,1,1)$ have the same image but old price margins $2h^2-3$ and $-2h-2$. The price and prefix analysis above controls all outcomes in the new box and gives exactly three rows.
