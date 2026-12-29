# Concentrating the spokes beats the proposed law on every $3k+2$ with $k\ge2$

Judith Schilling’s [2020 thesis, p. 73, Vermutung 6.2.3](https://publikationen.bibliothek.kit.edu/1000117773/64185860#page=81) proposes a family of minimizing laws for independent draws of triples. The statement concerns the **mean number of draws**. It is distinct from Vermutung 6.2.2, about $3k+4$ coupons on the same page.

Fix $k\ge2$. Two coupons are central. Partition the other $3k$ into $k$ triples called anchors. A spoke is a triple consisting of the two central coupons and one other coupon. Write $T$ for the first draw at which every coupon has been seen. Set $H_k=\sum_{j=1}^k1/j$ and
$$G_k=(k+1)H_{k+1}=(k+1)H_k+1.$$

**Theorem.** Give each anchor mass $1/(k+1)$. Give each of the three spokes meeting the first anchor mass $1/[3(k+1)]$. Give all other triples mass zero. This law satisfies
$$\mathbb E T\le G_k-37/280.$$
Every law in Schilling’s proposed family, including every relabeling, satisfies
$$\mathbb E T> G_k-1/10.$$
Thus the proposed laws all lose by more than $9/280$ draws on average. This refutes the conjecture for each $k\ge2$. It leaves the global optimum undecided. See [the prior result at $k=1$](SCOPE.md).

## A comparison time

Let $B$ be the first time all $k$ anchor labels and at least one spoke have appeared. This suffices for collection. For equal anchor masses $b>0$ and total spoke mass $q>0$ put $r=q/b$, so $b=1/(k+r)$. When $j$ anchors remain unseen, the mean wait to the next new anchor is $1/(jb)$. The chance that all anchors arrive before the first spoke is $\prod_{j=1}^k j/(j+r)$, since a race between the $j$ unseen anchors and the spokes ignores all other draws. On this event the further mean wait for a spoke is $1/q$. These computations use only the geometric waiting time and independence of draws after a first-hit time, obtained by conditioning on its finite prefix. Thus
$$
\mathbb E B=(k+r)H_k+P_k(r),\qquad
P_k(r)=\frac{k!}{r(r+1)\cdots(r+k-1)}.
$$
Define $L_k(r)=\mathbb E B-G_k=(r-1)H_k+P_k(r)-1$. We have
$$
L_{k+1}(r)-L_k(r)=\frac{r-1}{k+1}(1-P_{k+1}(r))\ge0,
$$
since $P_{k+1}(r)=(k+1)P_k(r)/(k+r)$ is decreasing in $r$ and equals one at $r=1$. Consequently
$$L_k(r)\ge L_2(r)=\frac{(r-1)^2(3r+4)}{2r(r+1)}.$$

## The proposed family

Schilling assigns mass $b$ to every anchor, mass $\alpha$ to every spoke, and zero elsewhere, with $kb+3k\alpha=1$. Write $q=3k\alpha$. If $q=0$, the central coupons never arrive. First suppose $b,q>0$ and $r=q/b\le4$.

Let $A_i$ be the first time anchor $i$ is drawn and $S_i$ the first time all three of its spokes have appeared. If $A_i>T$, then $S_i\le T$. Some spoke must appear by $T$, so pathwise
$$
B-T\le\sum_{i=1}^k(A_i-S_i)_+ .
$$
For $h=\alpha/b=r/(3k)$ the probability that the three spokes precede their anchor is $\prod_{j=1}^3 jh/(1+jh)$ by the same race rule. On this event the mean residual wait at $S_i$ is $1/b$. Hence
$$
\mathbb E(B-T)\le U_k(r)=k(k+r)\prod_{j=1}^3\frac{jh}{1+jh}
=\frac{2kr^3}{(3k+r)(3k+2r)} .
$$
For $0<r\le4$, the denominator divided by $k$ exceeds or equals its value at $k=2$ since the difference is $(k-2)(9-r^2/k)$. Thus $U_k(r)\le U_2(r)=2r^3/[(r+3)(r+6)]$. On $0<r\le1$ this is at most $1/14$ by monotonicity of $r$, $r/(r+3)$ and $r/(r+6)$. For $1\le r\le4$ put $t=r-1$. Then
$$
10r(r+1)(r+3)(r+6)(L_2(r)+1/10-U_2(r))
=16-74t+723t^2+539t^3+(81-5t)t^4>0 .
$$
Indeed the quadratic has negative discriminant and $t\in[0,3]$. This gives $\mathbb E T>G_k-1/10$.

For $r>4$ or $b=0$, choose one representative coupon in each anchor. Their hit events on one draw are disjoint and each has probability $b+\alpha$. Since $q>4/(k+4)$ in either case,
$$
\mathbb E T\ge \frac{H_k}{b+\alpha}
=\frac{kH_k}{1-2q/3}>
\frac{k+4}{1+4/(3k)}H_k
=(k+1)H_k+\frac{5k-4}{3k+4}H_k\ge G_k-1/10.
$$
The last step uses $(5k-4)/(3k+4)\ge3/5$ and $H_k\ge3/2$. Permuting the coupons preserves completion time word by word.

## Concentration on one anchor

For the competing law, $r=1$ and $\mathbb E B=G_k$. Every anchor except the first is necessary. There is a saving precisely when the other $k-1$ anchors and all three spokes precede the first anchor. At the moment the last of those required labels appears, collection is complete and the residual wait for the first anchor has mean $k+1$.

For $z>0$ write $C_k(z)=(k-1)!/\prod_{i=0}^{k-1}(z+i)$. For a specified set of $j$ spokes, the probability that all other $k-1$ anchors precede the first anchor and every one of these specified spokes, and that the first anchor then precedes those $j$ spokes, is
$$
\prod_{i=1}^{k-1}\frac{i}{i+1+j/3}\cdot\frac1{1+j/3}=C_k(1+j/3).
$$
This is the event that the other anchors precede the first and the specified spokes follow it. Inclusion-exclusion over spokes following the first anchor gives the mean saving
$$
\Delta_k=(k+1)\big[C_k(1)-3C_k(4/3)+3C_k(5/3)-C_k(2)\big]
=1-3a_k+3d_k ,
$$
where $a_k=(k+1)C_k(4/3)$ and $d_k=(k+1)C_k(5/3)$.

Here is a discrete check that $\Delta_k$ increases. The ratio $a_k/d_k$ starts at $5/4$ for $k=1$, and multiplies by $(3k+5)/(3k+4)$ at each step. Thus
$$
\frac{a_k}{d_k}\ge\frac{2k+3}{k+3}
$$
by induction, since $(2k+3)(k+4)(3k+5)-(2k+5)(k+3)(3k+4)=2k(k+1)>0$. Using $C_{k+1}(z)=k C_k(z)/(k+z)$ gives
$$
\Delta_{k+1}-\Delta_k
=\frac{(k+4)a_{k+1}-(2k+5)d_{k+1}}{k(k+2)}\ge0 .
$$
Here the ratio bound is applied at $k+1$. At $k=2$, $a_2=27/28$, $d_2=27/40$, and $\Delta_2=37/280$. This proves the claimed separation using only finite products and geometric waits.
