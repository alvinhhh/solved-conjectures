# All minimizing and maximizing orders of a wheel

All claims use the two positive parameters of [Yaqubi–Mirzavaziri, §5](https://arxiv.org/pdf/2612.39302v1#page=5).

Let the graph be the cone over the simple cycle of length $m\ge3$. Write $Q_{<}=4\operatorname{Var}(\mathrm{exc}_{<})-\operatorname{Var}(\mathrm{fix})$ and $q=\min_{<}Q_{<}$. Rotate a linear order cyclically to put the hub first. Rotation leaves cycle circulations and the variance unchanged. Walk once around the rim and record the signs $s_i=+1$ for an ascent and $-1$ for a descent, with $i$ modulo $m$. All nonconstant sign words are feasible because they orient the rim acyclically.

**Minimum.** The signs alternate for even $m$. For odd $m$ exactly one adjacent pair of signs agrees, counting the wraparound pair.

**Maximum.** All signs but one agree.

These are necessary and sufficient, including all ties. When $m=3$ both conditions hold for every order.

## Proof

Let $Z$ denote total weight and $P_j$ total weight for a path on $j$ vertices. Then $P_0=1$, $P_1=xy$, and $P_j=xyP_{j-1}+xP_{j-2}$ by resolving an end vertex. Write $S=\sum_i s_i$ and $U_{i,d}=\sum_{j=0}^{d-1}s_{i+j}$. Every simple cycle of length at least three is the full rim or a rim path of $d$ edges, $1\le d\le m-1$, closed through the hub. In the latter case the two hub comparisons cancel and the unused vertices form a path. In the former case only the hub remains. Counting both orientations in [Theorem 5.1](https://arxiv.org/pdf/2612.39302v1#page=6) gives the exact score

$$
ZQ_{<} = 2x(xy)S^2+\sum_{d=1}^{m-1}2xP_{m-d-1}\sum_{i=0}^{m-1}U_{i,d}^2.
$$

All coefficients are positive.

For the minimum, odd $d$ forces $U_{i,d}^2\ge1$. If $m$ is even, alternation attains every odd-window lower bound and makes all even windows and $S$ zero. If $m$ is odd, $S^2\ge1$ and for even $d$,

$$
\sum_i U_{i,d}^2\ \ge\ 2\sum_i|U_{i,d}|\ \ge\ 2d|S|\ \ge\ 2d
$$

because each window sum is even and their total is $dS$. A word alternating except at a single equal pair attains all bounds. An odd window always sums to $\pm1$. An even window sums to zero or twice the majority sign. This follows by splitting the window at the unique equal pair into two alternating strings if it crosses that pair. In both parities of $m$, the inner sum for $d=2$ is four times the number of adjacent equal pairs. Its required minimum forces exactly the claimed pattern.

For the maximum, $|S|\le m-2$ with equality exactly for a singleton minority sign. For each $2\le d<m$ at least $d$ windows are mixed. Indeed, if the maximal constant circular runs have lengths $r_j$, the number of constant windows is $\sum_j\max(r_j-d+1,0)$. With one contributing run use $r_j\le m-1$. With two or more use $m-2(d-1)\le m-d$. Each mixed window has square at most $(d-2)^2$, and the total is at most

$$
(m-d)d^2+d(d-2)^2.
$$

A singleton minority sign realizes all these bounds at once. The positive rim term forces the same condition for any maximizing order. This proves both assertions.

## Five rim vertices, by hand

This is the graph $K_6-E(C_5)$, relabeling the five nonuniversal vertices in the order of the **present** rim. Write $a=2xP_3$, $b=2xP_2$, $c=2xP_1$, $d=2x$. They are the two-direction masses for one hub cycle of rim-path length 1, 2, 3, 4 respectively. The rim also has mass $c$. If $A=\sum_i s_i s_{i+1}$, direct expansion using $S^2=5+2A+2\sum_i s_i s_{i+2}$ gives

$$
ZQ_{<}=5a+10b+10c+5d+2(b+c)A+(2c+3d)S^2.
$$

The three possibilities $(A,S^2)=(-3,1),(1,1),(1,9)$ have respectively 80, 30, 10 orders with hub first. A singleton minority gives 10 sign words and each forces the order. Two runs, one of length two and one of length three, give 10 words, each with three ways to interleave the internal vertices of two chains from the sole source to the sole sink. The other $120-10-30=80$ orders give the minimum. In particular

$$
Zq=5a+4b+6c+8d,\quad ZO=5a+6c,\quad ZL=15a+20b+30c+30d .
$$

Here are independent checks of the covariance costs. A nonedge joins two rim vertices at distance two. Their common neighbors are the intermediate rim vertex and the hub. Count the two-edge paths between the endpoints in the contributing cycles. The unique four-cycle through both neighbors supplies two such paths. Among the five-cycles, two hub paths use the short rim segment, one hub path uses the complementary long segment with the chosen endpoints, and the rim itself uses the short segment. Three Hamilton cycles contain the short segment. Thus $ZW=2b+4c+3d$.

For disjoint nonedges the four endpoints induce a path on four rim vertices. Only the matching of the two outer edges of that path can contribute to $J$. They are traversed consistently along the rim, with both directed edges pointing from one nonedge to the other in one of the two orientations. The full rim, one hub cycle using the three-edge path and three Hamilton cycles contain both. Therefore $ZJ=2c+3d$. With two partners per nonedge this gives

$$
Zc_p=4b+4c,\qquad ZD=8b+12c+6d .
$$

Thus $ZD-2Zc_p=4c+6d>0$ and $3Zc_p-ZD=4b-6d$. The [sorted-cost criterion](ORDERS.md) certifies four colors on this wheel **exactly when** $P_2=(xy)^2+x>3/2$. In particular it works for every $x,y\ge1$. The graph still has chromatic number four outside that parameter range.

At $x=y=1$ one has $(a,b,c,d)=(6,4,2,2)$. The hub may be fixed with 13 choices on the rim, transposed with $5P_4=25$ choices, or in a longer cycle with $5(a+b+c+d)=70$ choices. Hence $Z=108$. The scores are $74,122,202$ as claimed. Also $ZW=22$, $ZJ=10$, $Zc_p=24$, $ZD=68$, $ZO=42$, $ZB=1250$. With $x=1$ and $y$ variable the fixed-point enumerator is

$$
Z(y)=y^6+10y^4+10y^3+30y^2+32y+25,
$$

from the same hub decomposition. Thus $\operatorname{Var}F=265/162$ at $y=1$, and the minimum excedance variance is $47/81$.

The [finite checks](verify.py) test the extremal sign words through rim length ten and the weighted counts at $x=y=1$ for the rim of length five.
