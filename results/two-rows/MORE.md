# Four voter types with any prescribed number of rows above three

**Theorem.** Let $m\ge3$ and $r\ge4$ be integers. There is a complete simple game with four intrinsic voter types, exactly $r$ shift-minimal winning profiles and set of positive ordinary trade lengths $m\mathbb Z_{>0}$.

We modify [the three-row construction](COMMON.md) in two ways. Give the short losing omission $C$ one voter of the last class, and give $E$ a second voter of the third class. This exposes a new maximal winning omission of size $k$. Increasing the first class then produces as many further maximal winning omissions as desired. Only the original five profiles, with their adjusted counts, will be tied at the quota.

## Parameters

Put $q=r-3$, $h=m-2$ and write

$$
 p=2q+1,\quad k=p(h+1),\quad M=ph+2=k+2-p,\quad L=(k-1)M-p.
$$

We have $k\ge 2p$, $M>p$, $qh<k$, $k>p$ and

$$
 2L-kM=(k-2)M-2p>0,\qquad L>pqh .
$$

Indeed $p\ge3$, $k\ge6$, and $L>(k-2)M$ with $k-2\ge q$.

Use the following class capacities, strictly decreasing positive prices and omitted price threshold.

$$
 n=(qh,k,k+2,k+1),\qquad
 w=(L+M+p,L+M,L+1,L),\qquad T=(k+1)L+kM.
$$

As before, the coalition with omission $v$ wins if $w\cdot v<T$ and loses if $w\cdot v>T$. The five ties have the following outcomes.

| Omission | Profile | Coalition |
|---|---|---|
| $E$ | $(h,k-1-h,2,0)$ | wins |
| $A$ | $(0,1,p,k+1-p)$ | wins |
| $C$ | $(0,k,0,1)$ | loses |
| $D$ | $(1,0,0,k+1)$ | loses |
| $B$ | $(0,0,k+2,0)$ | loses |

All profiles fit, and $C$ gives $0<T<w\cdot n$. Strictly decreasing positive prices make victory monotone under addition and promotion. Voters within a class are equivalent. The tied winner $n-A$ contains a voter in each of the first three classes and omits at least one in each of the last three. Downgrading across any adjacent boundary gives a strict loss, proving all four types are distinct.

## The $r$ rows

Write $v=(z,b,c,a)$, $N=z+b+c+a$ and $S=z+b$. Its price is $LN+MS+pz+c$. Consider

$$
 Y=(qh,k-qh,0,0),\qquad X=(0,0,k+1,1),\qquad
 E_s=(sh,k-s(h+1),s+1,0)\quad(1\le s\le q).
$$

In particular $E_1=E$. All these profiles fit since $q\le p$.

* If $N\le k$, the omission is dominated in prefix order by $Y$, whose price excess over $T$ is $pqh-L<0$.
* If $N=k+1$ and $S\ge k$, the excess is $M(S-k)+pz+c\ge0$, with equality only at $C$. These are losses.
* Suppose $N=k+1$ and $S=k-s$ for some $s\ge1$. The excess is

$$
 p(z-sh)+c-2s,\qquad 0\le c\le s+1.
$$

For $s\le q$, if $z>sh$ this is at least $p-2s>0$. If $z\le sh$, it is at most $1-s\le0$, with equality only for $s=1,z=h,c=2$, namely $E$. These winning omissions are all dominated by $E_s$. When $s>q$, all omissions are dominated strictly by $E_q$ since $z\le qh$ and $S<k-q$. Strict prefix dominance strictly increases price, so these omissions all win and none is tied.
* When $N=k+2$, the excess is $M(S-1)+pz+c-p$. This is positive if $S\ge2$. At $S=1,z=1$ it is $c$, giving defeat even at the tie $D$. At $S=1,z=0$ it is $c-p$, giving victory precisely for $c\le p$ with equality of price only at $A$. All these winning omissions are dominated by $A$. At $S=0$ the excess is $c-(k+2)$, giving victory for $c\le k+1$ and a losing tie at $B$. All the winning omissions here are dominated by $X$.
* For $N\ge k+3$ the excess is at least $2L-kM>0$.

This proves the tie claim. The stated maximal omissions giving victory have prefixes

$$
\begin{array}{c|rrrr}
 Y & qh & k & k & k\\
 E_s & sh & k-s & k+1 & k+1\\
 A & 0 & 1 & p+1 & k+2\\
 X & 0 & 0 & k+1 & k+2 .
\end{array}
$$

As $s$ increases, the first prefix rises and the second falls. The second and last prefixes separate $Y$ from the $E_s$, and the first and last separate all these from $A,X$. The latter two are incomparable since $p<k$. Thus the complements are exactly $q+3=r$ shift-minimal winning profiles.

## The trade lengths

A trade uses only tied omissions by price balance. With multiplicities $e,u,v,d,f$ for $E,A,C,D,B$ in that order, total sizes and equal lengths imply $e=v$. First and second coordinates then give $d=he$ and $u=(h+1)e$. Equal lengths force $f=e$. Conversely,

$$
 E+(h+1)A=B+C+hD
$$

holds in every coordinate since $k=p(h+1)$. The cyclic assignment in [the three-row proof](COMMON.md) gives an ordinary trade of length $h+2=m$. Every positive length is a multiple of $m$, and every such multiple occurs.

At $r=4$ one can reduce the population by choosing $p=1$ if $m\ge4$, and $p=2$ if $m=3$. In this special case $q=1$, so $z\le h$ makes the branch $1\le s\le q,\ z>sh$ impossible. The inequalities needed elsewhere are $k>p$, $M>p$, $2L-kM>0$ and $L>ph$. They hold since for $p=1$ one has $k=h+1\ge3$ and $M=k+1$, and for $p=2$ one has $k=M=4$. This gives $4m-2$ voters for $m\ge4$ and 16 voters for $m=3$.
