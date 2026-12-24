# The missing range of the complete-graph edge-irregulator formula

Let $G$ be the graph formed by the **deleted** edges of a complete graph. Its complement is locally irregular if the ends of every remaining edge have distinct degrees. Since complementation preserves equality of degrees, the requirement on $G$ is exactly that each degree class be a clique. This is the starting point of [Luo's argument](https://arxiv.org/pdf/2612.33060v1#page=2).

Write

$$
n=\binom h2+t,\quad 1\le t\le h,\quad D=h-t,\quad B=2\binom h3+(h-1)t.
$$

We resolve [the question in §9](https://arxiv.org/pdf/2612.33060v1#page=15). For $D>2t$, put

$$
M=tD+(t-1)(2t-1),\quad z=\lceil2\sqrt M\rceil.
$$

Then the minimum number of deletions is

$$
\boxed{I_e(K_n)=\left\lfloor\frac{B+z-3t+3}{2}\right\rfloor.}
$$

Equivalently it is $\binom h3+1+\lceil (h-4)t/2+\sqrt{1+t(h+t-3)}\rceil$. The greatest size of a locally irregular graph is $\binom n2-I_e(K_n)$. We prove both the lower bound and realizability directly. In particular we do not need to decide which individual partitions maximize the cut expression.

## 1. Counting the missing vertices

For $1\le j<h$, let $u_j$ be the deficit in the class of degree $h-1-j$. Its size is $h-j-u_j$, since a clique at that degree has at most $h-j$ vertices. Pad the list by zeros and set

$$
U=\sum_j u_j,\qquad q=\sum_j j u_j.
$$

There are $X=t+U$ vertices of degree at least $h-1$. Let $v\ge0$ be their total degree in excess of $(h-1)X$. Compared with filling every lower class to capacity, each missing vertex contributes an extra $j$ to the sum before adding this excess. Thus

$$
2|E(G)|=B+q+v.
$$

The high vertices send at least $X(h-X)+v$ edges to the lower classes, even if all pairs among them are edges. The lower classes can supply at most $\sum_j u_j(h-j-u_j)$ such edges, because their internal edges are compulsory. Rearranging gives Luo's inequality

$$
0\le v\le F(u)=(t+U)^2-ht-\sum_j u_j^2-q. \tag{1}
$$

## 2. Compression and parity

A part of size $j$ means one unit of $u_j$. Split any part $j\ge3$ into $1$ and $j-1$. The weight $q$ is unchanged, and $F$ increases by

$$
2(t+U-u_1-u_{j-1}+u_j-1)>0.
$$

Indeed $U-u_1-u_{j-1}\ge u_j\ge1$. We may optimize over formal deficit lists without requiring these intermediate moves to give graphs. The process terminates because $U$ increases and is at most $q$. With $b$ parts of size two and $q-2b$ of size one, (1) becomes

$$
S(q,b)=(2t-1)q-tD+2b(q-t-2b).
$$

For the corresponding direct inequality in [DeficitReduce](../../lean/DeficitReduce.lean), take $b=\sum_{j\ge2}u_j$. Splitting repeatedly gives this same $b$. Equivalently, bound the cross terms of $b^2$ by $2b\sum_{j\ge2}(j-2)u_j$ in addition to the diagonal sum.

Completing the square gives

$$
4S(q,b)=(q+3t-2)^2-4M-(q-t-4b)^2. \tag{2}
$$

For any admissible graph $S(q,b)\ge0$, so $q\ge z-3t+2$. Since the degree sum is even, define $k$ to be the least integer at least $z-3t+2$ with $B+k$ even. The degree sum is at least $B+k$, giving the claimed lower bound. This use of parity matters. For instance at $h=5,t=1$ the raw bound is 3, but $B=24$ forces $k=4$.

## 3. Three classes suffice

We first bound $t+2\le k\le D$. For the lower bound use $(4t-1)^2<4M$, since $D\ge2t+1$. For the upper bound, if $t=1$ then $S(D,0)=0$ and $B+D$ is even. If $t\ge2$ then $S(D-1,0)=t(D-2)-D+1\ge D-3\ge0$. Equation (2) gives $z-3t+2\le D-1$ in this second case, leaving room to round up by one.

Choose

$$
b=\left\lfloor\frac{k-t+2}{4}\right\rfloor,\qquad a=k-2b,\qquad F=S(k,b).
$$

Then $b\ge1$ and $a\ge t+2b-2\ge b$. We have $-2\le k-t-4b\le1$. Equation (2) gives $4F\ge-4$. Also $F\equiv k-tD\equiv B+k\equiv0\pmod2$, since $t(h-1)-tD=t(t-1)$ is even. Hence $F\ge0$.

Take cliques of orders $1,2,\ldots,h-3$, with no edges from them to the other vertices. The three remaining classes have sizes and desired degrees as follows.

| Size | Degree | Required external ends |
|---|---|---|
| $u=h-2-b$ | $h-3$ | $bu$ |
| $w=h-1-a$ | $h-2$ | $aw$ |
| $s=t+a+b$ | $h-1$ | $(h-s)s$ |

Their sizes sum to $2h-3+t$. They are nonnegative, since $h\ge t+k$ gives $u\ge a$ and $w\ge b$. The entries in the last column account for all the ends still needed after making the classes cliques. Direct substitution gives $bu+aw-(h-s)s=F$. Also $aw-bu=(a-b)(h-1-a-b)+b\ge0$.

We claim $F\le2bu$. The number $k-2$ falls strictly below $z-3t+2$, so (2) implies $S(k-2,b)<0$. Since $S(k,b)-S(k-2,b)=4t+4b-2$ and $F$ is even, we have $F\le4(t+b-1)$.

* When $b\ge2$, $u\ge t+a+b-2\ge t+b$, so $bu\ge2(t+b)$.
* When $b=1$ and $t\ge2$, $u=h-3\ge3t-2\ge2t$.
* When $b=t=1$ and $h\ge5$, $u\ge2$. The remaining case is $h=4,t=1$, where $k=3$ and $F=0$.

This proves the claim. Put $x=F/2$. Choose $x$ edges between the first two classes, $bu-x$ between the first and third, and $aw-x$ between the second and third. All three numbers are nonnegative. They fit into the available pairs because $x\le bu\le uw$, $b\le s$ and $a\le s$. These choices give precisely the required class totals, including the third.

## 4. Make the individual degrees agree

Start with any placement of the indicated numbers of edges on distinct pairs. If a class has two vertices above and below its prescribed degree, say $i$ above and $j$ below, there is a vertex outside the class adjacent to $i$ and not to $j$. All vertices in the class have the same internal degree. Move the edge to $j$ while keeping its outside endpoint. This preserves every class total and every compulsory clique.

The sum of absolute deviations from the prescribed degrees decreases by two. The process therefore ends. Since each class average is its prescribed degree, every vertex now has its prescribed degree. This is the elementary balancing step behind joint degree matrix realization, also used in the source paper.

The classes have distinct degrees and are cliques. Thus the complement is locally irregular. The deficits are $a,b$ and the high vertices have zero excess, so the degree sum is $B+a+2b=B+k$. This attains the lower bound.

The argument settles the formula question. It does not need a classification of all optimal graphs. See the [prior results and verification details](README.md).
