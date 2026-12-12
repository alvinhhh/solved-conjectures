# Two lower bounds for the inverse power index problem

[Question and sources](README.md) · [Formal statement](../../lean/InversePower.lean) · [Finite checks](verify.py)

## Statement and notation

Let $n\ge2$. A **simple game** is an increasing function $v$ from subsets of $\{1,\ldots,n\}$ to $\{0,1\}$, with $v(\varnothing)=0$ and $v(\{1,\ldots,n\})=1$. Number the two designated voters $1$ and $2$ in the order specified by the target. This puts no ordering constraint on their powers.

* The Shapley–Shubik index $s_i$ is the probability that, in a uniformly random ordering of all voters, adding $i$ to the set of predecessors turns a loss into a win.
* Let $r_i$ be the probability of such a change when each voter other than $i$ is independently included with probability $1/2$. Set $p_i=r_i/\sum_j r_j$. This is the normalized Banzhaf index because every count of swings is divided by the same $2^{n-1}$.

Every order crosses from losing to winning exactly once. Thus $\sum_i s_i=1$ and there is at least one swing, so $p$ is defined and $\sum_i p_i=1$.

**Theorem.** For $d=(3/4,1/4,0,\ldots,0)$ and $m=\lceil n/2\rceil$,

$$
\lVert s-d\rVert_1\ge\frac13,\qquad
\lVert p-d\rVert_1\ge\frac{k_m}{l_m}>\frac{14}{37}.
$$

The pairs $(k_m,l_m)$ follow the recurrence in the Banzhaf section below. These are the bounds from [Conjecture 1 of the 2012 preprint](https://arxiv.org/pdf/1211.6353#page=5) and imply [Conjecture 13 of the 2014 preprint](https://arxiv.org/pdf/1405.0823#page=6).

We use the full sum of absolute differences. If $y$ is either power vector and $U$ is any subset of voters, then

$$
\left|\sum_{i\in U}(y_i-d_i)\right|\le \tfrac12 \lVert y-d\rVert_1 .
$$

Indeed the discrepancies sum to zero, so their positive and negative parts have equal total mass. Both proofs apply this observation to small sets of voters.

## The Shapley–Shubik bound

We prove $\lVert s-d\rVert_1\ge 1/3$. The key estimate concerns two moments of a single increasing event. We will apply it to two restrictions of the game, taking the dual of one of them.

### A differential inequality

Let $q(t)$ be the probability of an increasing Boolean event when each input is independently present with probability $t$. We allow constant events and zero inputs. Summing over input sets shows that $q$ is a polynomial, with $0\le q(t)\le1$ on $[0,1]$.

For fixed $0<t<1$ put

$$
P(u)=2(1-t)u,\qquad Q(u)=t^2+(1-2t)u,\qquad H(u)=t(1-u),
\qquad L(u)=\min\{P(u),Q(u),H(u)\}.
$$

Since $P-Q=u-t^2$ and $Q-H=(1-t)(u-t)$, the active lines are $P,Q,H$ in that order, with breakpoints $t^2,t$. We claim

$$
t(1-t)q'(t)\ge L(q(t)).
$$

For the constants $0,1$ both sides vanish. For the induction step, fix one input first to zero and then to one, obtaining probabilities $a(t)\le b(t)$ by monotonicity. Write $a,b,q$ for the values at $t$. Conditioning gives $q=(1-t)a+tb$. Differentiating and applying the induction hypothesis to the two restrictions reduces the claim to

$$
(1-t)L(a)+tL(b)+t(1-t)(b-a)\ge L(q).
$$

On a single piece this follows from affinity. On adjacent pieces let $J,K$ be the two active lines at $a,b$ respectively, meeting at $z\in[a,b]$. The drop in slope is either $1$ or $1-t$. If $q\le z$, use $L(q)\le J(q)$. The excess of $J(q)$ over $(1-t)L(a)+tL(b)$ is

$$
t(J(b)-K(b))\le t(b-z)\le t(b-q)=t(1-t)(b-a).
$$

If $q\ge z$, use $L(q)\le K(q)$ instead. The excess is at most $(1-t)(z-a)\le(1-t)(q-a)=t(1-t)(b-a)$. Finally, if $a\le t^2$ and $b\ge t$, expansion gives

$$
(1-t)P(a)+tH(b)+t(1-t)(b-a)-Q(q)=(1-t)^2a\ge0.
$$

This proves the claim, including ties at the breakpoints.

### Comparison at a crossing

For $0\le c\le1$ consider either of the functions

$$
h(t)=ct^2\qquad\text{or}\qquad h(t)=t^2+ct(1-t).
$$

They lie on the first and second pieces respectively, so direct differentiation gives $t(1-t)h'(t)=L(h(t))$. If $q(z)=h(z)$ for some $0<z<1$, then

$$
(t-z)(q(t)-h(t))\ge0\qquad(0\le t\le1).
$$

Indeed, let $D=q-h$. We have $t(1-t)D'\ge L(q)-L(h)$. All slopes of $L$ lie between $-t$ and $2(1-t)$. Where $D\le0$, the right side is at least $2(1-t)D$, so $(D/t^2)'\ge0$. Where $D\ge0$, it is at least $-tD$, so $(D/(1-t))'\ge0$.

If $D(x)<0$ for $z<x<1$, take the last zero in $[z,x]$. From that zero to $x$, the mean value theorem makes $D/t^2$ nondecreasing, a contradiction. If $D(x)>0$ for $0<x<z$, use $D/(1-t)$ from $x$ to the first zero in $[x,z]$. The zero sets used here are nonempty and compact. Continuity gives the endpoint inequalities.

### The moment estimate

Write

$$
X=\int_0^1 t q(t)\,dt,\qquad Y=\int_0^1(1-t)q(t)\,dt,\qquad R=X-Y.
$$

We will show

$$
R\ge\min\{2Y,\ 1/6,\ 1-2X\}.
$$

In particular $R\ge0$, since $X,Y\in[0,1/2]$.

First suppose $q(1/2)\le1/2$. If $q(1/2)\ge1/4$, choose $h(t)=t^2+ct(1-t)$ with $c=4q(1/2)-1\in[0,1]$. The curves agree at $1/2$, so $(2t-1)(q-h)\ge0$. Integration gives $R\ge1/6$ because

$$
\int_0^1(2t-1)t^2\,dt=\frac16,\qquad
\int_0^1(2t-1)t(1-t)\,dt=0.
$$

Now suppose $q(1/2)<1/4$. If $q(3/4)\le9/16$, choose $h(t)=ct^2$ with $c=16q(3/4)/9\in[0,1]$. The crossing at $3/4$ gives $(4t-3)(q-h)\ge0$. Since $\int_0^1(4t-3)t^2\,dt=0$, we obtain $X-3Y\ge0$, or $R\ge2Y$.

Otherwise $q(3/4)>9/16$, so $q(z)=z^2$ for some $1/2<z<3/4$. Put $\lambda=(2z-1)/(1-z)\in(0,2)$. The increasing linear function $(2t-1)-\lambda(1-t)$ vanishes at $z$. Its product with $q(t)-t^2$ is nonnegative. Integrating and using $\int_0^1(1-t)t^2\,dt=1/12$ gives

$$
R-\frac16\ge\lambda\left(Y-\frac1{12}\right),
\qquad
R\ge\left(1-\frac\lambda2\right)\frac16+\frac\lambda2\,2Y
\ge\min\{1/6,2Y\}.
$$

This proves $R\ge\min\{1/6,2Y\}$ whenever $q(1/2)\le1/2$. If $q(1/2)>1/2$, complement all inputs and then the output. The resulting event is increasing and has probability $q^*(t)=1-q(1-t)$. Substituting $u=1-t$ gives $X^*=1/2-Y$ and $Y^*=1/2-X$. Thus $R^*=R$ and the preceding bound gives $R\ge\min\{1/6,1-2X\}$. This completes the moment estimate.

### Applying the estimate to the two voters

For each voter $i$, the Shapley–Shubik index $s_i$ is the integral from $0$ to $1$ of the probability that adding $i$ changes the outcome when each other voter is independently present with probability $t$. Indeed, a fixed set of $k$ predecessors occurs in $k!(n-1-k)!$ of the $n!$ orders. Its integrated probability agrees with this fraction since

$$
I(k,m)=\int_0^1 t^k(1-t)^m\,dt=\frac{k!\,m!}{(k+m+1)!}.
$$

For nonnegative integers $k,m$, this follows from $I(0,m)=1/(m+1)$ and integration by parts giving $I(k,m)=kI(k-1,m+1)/(m+1)$ for $k\ge1$. Take $m=n-1-k$ and sum over the pivotal sets.

Let $A,B,C,F$ be the probabilities of winning with the first two bits fixed to $00,10,01,11$, respectively, and all remaining bits independent with probability $t$. Each restriction is increasing. By monotonicity the probability of a swing is the difference between the winning probabilities with that voter present and absent. Conditioning on the other distinguished voter gives

$$
\begin{aligned}
s_1&=\int_0^1\big[(1-t)(B-A)+t(F-C)\big]\,dt,\\
s_2&=\int_0^1\big[(1-t)(C-A)+t(F-B)\big]\,dt.
\end{aligned}
$$

Take $q_1=C$ and $q_2(t)=1-B(1-t)$, with moments $X_i,Y_i,R_i$ as above. Set

$$
E=\int_0^1\big[(1-t)A+t(1-F)\big]\,dt\ge0.
$$

Using the dual moment identities for $B$ gives

$$
s_1=1-X_1-X_2-E,\qquad s_2=Y_1+Y_2-E.
$$

Suppose $\lVert s-d\rVert_1<1/3$. Applying the subset discrepancy bound to $\{1\}$, $\{2\}$ and $\{1,2\}$ gives $s_1>7/12$, $s_2>1/12$ and $s_1+s_2>5/6$. Consequently

$$
X_1+X_2+E<\frac5{12},\qquad
Y_1+Y_2-E>\frac1{12},\qquad
R_1+R_2+2E<\frac16.
$$

Since $E,X_i,R_i\ge0$, each $X_i<5/12$ and $R_i<1/6$. Thus $1-2X_i>1/6$. The moment estimate forces $R_i\ge2Y_i$ for both events. Adding gives $R_1+R_2\ge2(Y_1+Y_2)>1/6$, a contradiction.

### Equality

With quota $3$ and weights $(2,1,1)$, voter $1$ is pivotal exactly when second or third in the order. By symmetry the other two voters split the remaining probability equally. Hence $s=(2/3,1/6,1/6)$ and the distance is $1/12+1/12+1/6=1/3$. Adding zero-weight voters preserves the uniform relative order of the three active voters, so equality is attainable for every $n\ge3$. For $n=2$ the two singleton outcomes give either a dictator or equal indices, and the minimum distance is $1/2$.

## The normalized Banzhaf bound

We prove the Banzhaf part of [Kurz’s Conjecture 1](https://arxiv.org/pdf/1211.6353#page=5). For $m=\lceil n/2\rceil$ the claim is

$$
\delta=\lVert p-d\rVert_1\ \ge\ \frac{k_m}{l_m}.
$$

We bound the combined influence of voters $3,\ldots,n$ in terms of $r_1-r_2$. Rounding this bound to the grid of possible swing counts gives the dependence on $m$.

### The recurrence and the two-voter case

The initial pairs are $(k_1,l_1)=(1,2)$ and $(k_2,l_2)=(2,5)$. For $m\ge3$ the recurrence is

$$
(k_m,l_m)=
\begin{cases}
(8k_{m-1}-1,\ 8l_{m-1}-2), & m\ \text{odd},\\
(2k_{m-1},\ 2l_{m-1}+3), & m\ \text{even}.
\end{cases}
$$

When $n=2$, if the two singleton coalitions have the same value, symmetry gives $p=(1/2,1/2)$. Otherwise the voter whose singleton wins is a dictator, giving $p=(1,0)$ or $(0,1)$. In all three cases $\delta\ge1/2=k_1/l_1$.

Assume henceforth that $n\ge3$. Put $N=4^{m-1}$. Then

$$
(k_m,l_m)=
\begin{cases}
\big((14N+4)/30,\ (37N+2)/30\big), & m\ \text{even},\\
\big((14N+1)/15,\ (37N-22)/15\big), & m\ \text{odd}.
\end{cases}
$$

Indeed $N=4$ gives $(2,5)$. Replacing $N$ by $4N$ takes the even row to the odd row by the update $(k,l)\mapsto(8k-1,8l-2)$ and the odd row to the even row by $(k,l)\mapsto(2k,2l+3)$. In particular,

$$
\frac{14}{37}<\frac{k_m}{l_m}\le \frac25.
$$

For the upper inequality, cross multiplication reduces to $4N\ge16$ in the even case and $4N\ge49$ in the odd case, where $N\ge16$. For the lower inequality, the cross-product differences are $37\cdot4-14\cdot2=120$ and $37+14\cdot22=345$, respectively.

### A dyadic form of cube isoperimetry

Write $\rho(u)=\min_{z\in\mathbb Z}|u-z|$. For dyadic $u$ let

$$
T(u)=\sum_{j\ge0}2^{1-j}\rho(2^j u)
    =2\rho(u)+\frac12 T(2u).
$$

This is twice the Takagi function. If $2^h u$ is integral, the terms with $j\ge h$ vanish. The function is nonnegative, even, $1$-periodic and subadditive. For the last property, adding nearest integers to $u$ and $v$ gives $\rho(u+v)\le\rho(u)+\rho(v)$, which applies term by term.

For a Boolean function $f$ on a uniform cube let $u=\Pr[f=1]$ and let $I(f)$ be the sum over coordinates of the probabilities that flipping the coordinate changes $f$. We will use

$$
I(f)\ge T(u).
$$

This is the [cube edge-isoperimetric inequality of Harper, Lindsey, Bernstein and Hart](https://people.maths.ox.ac.uk/keevash/papers/edge-iso.pdf#page=1) in the [Takagi formulation of the boundary profile given by Lev, Theorem 2](https://arxiv.org/pdf/1202.2566#page=4). On a $q$-dimensional cube, each edge between the two level sets contributes $2/2^q$ to $I(f)$, one contribution for each endpoint. We give a proof for the dyadic arguments needed here.

We first prove the dyadic case of [Boros’s inequality](https://dea.lib.unideb.hu/items/135d2d3f-e7b7-4d85-8e44-679a7e6192ca). In the normalization of [Allaart, Theorem 1](https://arxiv.org/pdf/1009.1308#page=2) with $\alpha=1$, it states that for dyadic $0\le a\le b\le1$,

$$
T\left(\frac{a+b}{2}\right)
\le b-a+\frac{T(a)+T(b)}2.
$$

To prove it, first suppose $a+b\le1$ and put $D(a,b)=T(a)+T(b)-T(a+b)$. We show $D(a,b)\ge4a$ by induction on a common denominator exponent $h$, so $2^ha$ and $2^hb$ are integers. If $h=0$ then $a=0$. Otherwise

$$
D(a,b)=2\big(\rho(a)+\rho(b)-\rho(a+b)\big)+\frac12D(2a,2b).
$$

* If $a+b\le1/2$, the first term vanishes and induction gives $D(2a,2b)\ge8a$.
* If $b\ge1/2$, then $a\le1/2$. The first term equals $4a$, and subadditivity gives $D(2a,2b)\ge0$.
* In the remaining case $b<1/2<a+b$, the first term equals $4(a+b)-2$. Evenness and periodicity give $D(2a,2b)=D(1-2b,1-2a)$. The reflected arguments are ordered, nonnegative, have sum at most $1$, and lie on the grid of exponent $h-1$. Induction gives a further contribution of at least $2(1-2b)$, bringing the total to $4a$.

Now $T((a+b)/2)=a+b+T(a+b)/2$, proving the midpoint estimate. If $a+b>1$, apply the estimate to $1-b,1-a$ and use $T(1-u)=T(u)$.

Split the cube along one coordinate into two functions $f_0,f_1$, ordering the slices so their densities satisfy $a\le b$. Then $u=(a+b)/2$. The split coordinate contributes $\Pr[f_0\ne f_1]\ge b-a$ since $b-a=\mathbb E[f_1-f_0]$. Every other coordinate contributes the average of its two slice influences. Starting with dimension zero, where $I(f)=T(u)=0$, induction therefore gives

$$
I(f)\ge b-a+\frac{I(f_0)+I(f_1)}2
     \ge b-a+\frac{T(a)+T(b)}2
     \ge T(u).
$$

### Four sections of the game

Let $A,B,C,F$ be the densities of the four sections obtained by fixing voters $1,2$ to $00,10,01,11$, respectively. Put

$$
x=C+1-B,\qquad E=\frac{A+1-F}{2},\qquad
W=\sum_{i=3}^n r_i,\qquad S=\sum_{i=1}^n r_i.
$$

Here $x,E,W\ge0$ and $S>0$, since a chain from the empty coalition to the full coalition contains a swing. Monotonicity identifies each conditional swing probability with the difference of the corresponding section densities. Thus

$$
\begin{aligned}
r_1&=\tfrac12(B-A+F-C)=1-x/2-E,\\
r_2&=\tfrac12(C-A+F-B)=x/2-E,\\
S&=1-2E+W,\qquad r_1-r_2=1-x.
\end{aligned}
$$

Each remaining voter’s flip probability averages its values in the four sections. Hence $4W$ is the sum of their four total influences. Keeping just the $01$ and $10$ sections and applying cube isoperimetry gives

$$
4W\ge T(C)+T(B)=T(C)+T(1-B)\ge T(x).
$$

We may assume $\delta<2/5$, since otherwise the bound already follows from the recurrence. The subset discrepancies for $\{3,\ldots,n\}$ and $\{1\}$ imply $W/S<1/5$ and $p_1>11/20$. Thus $5W<S\le1+W$, so $W<1/4$. Also

$$
1-x=S(p_1-p_2)=S(2p_1-1)+W>W.
$$

In particular $0\le x<1$.

### A lower bound for small $x$

For $0\le u\le1$ the first two terms of $T(u)$ sum to $\min\{4u,1,4(1-u)\}$. If $x\ge3/4$, this gives $4W\ge4(1-x)$, contradicting $1-x>W$. On $[1/4,3/4]$ the first two terms sum to $1$. On $[3/16,1/4]$ the first four sum to

$$
4x+\frac{1-4x}{2}+\frac{2-8x}{4}=1.
$$

Since $4W<1$, we conclude $x<3/16$.

We next prove that throughout this remaining interval,

$$
T(x)\ge\min\left\{8x-\frac4{15},\frac{14}{15}\right\}.
$$

For $0\le x\le1/8$, the first three terms give $6x\ge8x-4/15$. For the rest we need an estimate near the fixed point $2/5$ of the map $s\mapsto2-4s$. For every dyadic $s\in[0,1]$ we claim

$$
T(s)\ge\frac43-4\left|s-\frac25\right|.
$$

On $[0,1/4]$ the right side is $4s-4/15$, at most the sum $4s$ of the first two terms. On $[1/2,1]$ it is $44/15-4s$, at most both $1$ and $4(1-s)$. These cases include all dyadics of denominator at most $2$. For $1/4<s<1/2$ the first two terms sum to $1$ and

$$
T(s)=1+\frac14T(4s)=1+\frac14T(2-4s).
$$

The argument $2-4s$ lies in $[0,1]$ and has smaller dyadic denominator. Its distance from $2/5$ is $4|s-2/5|$. Substitution of the induction hypothesis proves the claim.

Now suppose $1/8\le x\le3/16$ and put $s=16x-2\in[0,1]$. The third and fourth terms use $\rho(4x)=1-4x$ and $\rho(8x)=8x-1$. Using $T(16x)=T(s)$ gives

$$
\begin{aligned}
T(x)
 &=4x+\frac{1-4x}{2}+\frac{8x-1}{4}+\frac{T(s)}{16}\\
 &=\frac34+\frac{s}{4}+\frac{T(s)}{16}\\
 &\ge\frac56+\frac{s}{4}-\frac14\left|s-\frac25\right|\\
 &=\min\left\{8x-\frac4{15},\frac{14}{15}\right\}.
\end{aligned}
$$

### Rounding on the swing-count grid

The numbers

$$
j=Nx,\qquad b=2NW
$$

are nonnegative integers. Each section density has denominator dividing $2^{n-2}$, which divides $N=2^{2m-2}$. For voter $i$, the $2^{n-1}$ configurations of the other voters are equiprobable, and $r_i$ is the fraction of those on which $i$ is pivotal. Thus $2Nr_i$ is an integer since $2^{n-1}$ divides $2N$. This proves integrality of $b$ for either parity of $n$.

We use the subset discrepancy bound twice, first for voters $3,\ldots,n$ together and then for voter $2$ alone. Since $S\le1+W$,

$$
\delta\ge\frac{2W}{S}\ge\frac{2b}{2N+b}.
$$

Also

$$
p_2=\frac{x/2-E}{1-2E+W}\le\frac{x/2}{1+W}=\frac{j}{2N+b},
$$

because clearing the positive denominators reduces the inequality to $E(1+W-x)\ge0$. Hence

$$
\delta\ge\frac12-2p_2\ge\frac12-\frac{2j}{2N+b}.
$$

The two terms of the lower bound on $T(x)$ meet at $x=3/20$. From $4W\ge T(x)$ we get

$$
b\ge\min\left\{4j-\frac{2N}{15},\frac{7N}{15}\right\}.
$$

Define

$$
j_-=\left\lfloor\frac{3N}{20}\right\rfloor,\qquad
b_-=4j_- - \left\lfloor\frac{2N}{15}\right\rfloor,\qquad
b_+=\left\lceil\frac{7N}{15}\right\rceil.
$$

If $j\ge3N/20$, integrality gives $b\ge b_+$. The first discrepancy bound therefore gives $\delta\ge 2b_+/(2N+b_+)$.

If $j<3N/20$, then $j\le j_-$ and $b\ge4j-\lfloor 2N/15\rfloor$. For $c=2N-\lfloor2N/15\rfloor>0$, the function $j\mapsto j/(c+4j)$ is increasing on $j\ge0$ by cross multiplication. The second discrepancy bound therefore gives

$$
\delta\ge \frac12-\frac{2j}{c+4j}
        \ge \frac12-\frac{2j_-}{2N+b_-}.
$$

Starting with $N=4$ at $m=2$, multiplication by $4$ interchanges the residues $4$ and $16$ modulo $60$. This determines all the roundings.

$$
\begin{array}{c|c|ccc}
m & N\bmod 60 & j_- & b_- & b_+\\ \hline
\text{even}&4 &(3N-12)/20 &(7N-28)/15 &(7N+2)/15\\
\text{odd} &16&(3N-8)/20  &(7N-22)/15 &(7N+8)/15
\end{array}
$$

Substituting in the two bounds gives

$$
\begin{array}{c|cc}
 & j<3N/20 & j\ge3N/20\\ \hline
m\ \text{even} &\dfrac{14N+4}{37N-28}&\dfrac{14N+4}{37N+2}\\[6pt]
m\ \text{odd} &\dfrac{14N+1}{37N-22}&\dfrac{14N+16}{37N+8}
\end{array}
$$

In the even row the right entry is smaller. In the odd row the left entry is smaller, since

$$
(14N+16)(37N-22)-(14N+1)(37N+8)=135N-360>0
$$

for $N\ge16$. In each row the smaller entry is precisely $k_m/l_m$. This proves the claimed bound for every $n\ge2$ and also gives the uniform lower bound $14/37$ in [Kurz’s Conjecture 13](https://arxiv.org/pdf/1405.0823#page=6).
