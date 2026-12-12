# The uniform approximation rate for the Shapley–Shubik index

Let $N$ be a finite electorate with labelled voters of nonnegative real weights $w_i$ summing to one. Write $w(A)=\sum_{i\in A}w_i$. Given a quota $0<q<1$, let $\phi_i$ be the probability that voter $i$ first brings the running weight to at least $q$ in a uniform random order. Define

$$
\mu=\min(q,1-q),\qquad
\rho(q,\delta)=\min\left\{1,\sqrt{\frac{\delta}{\mu}}\right\},
\qquad D(q,w)=\sum_{i\in N}|\phi_i-w_i|.
$$

**Theorem.** For every $0<q<1$ and $0<\delta\le1$,

$$
\frac{1}{512}\rho(q,\delta)
\ \le\
\sup_{\substack{N\ \mathrm{finite},\ w_i\ge0\\
                  w(N)=1,\ \max_i w_i\le\delta}} D(q,w)
\ \le\
\min\{2,512\rho(q,\delta)\}.
$$

The lower bound is witnessed by positive weights with maximum exactly $\min(\delta,1/4)$. Thus for $\delta\le1/4$ the same two bounds hold if the maximum is prescribed to equal $\delta$. Both bounds hold for strict crossing as well. The size of the electorate in the lower bound may depend on both parameters.

[Kurz, §5.3 and §6](https://arxiv.org/pdf/1808.03165v3#page=15) rules out a universal linear estimate and asks for the order of the approximation error. The theorem determines the worst-case order with a prescribed quota and weight cap, uniformly as the quota approaches either endpoint. It makes no assertion that every electorate has a discrepancy of this size, or that the numerical constants are optimal.

[Neyman](https://doi.org/10.1214/aop/1176993870) established qualitative convergence. The square-root lower order at half quota already follows from [Kurz, Corollary 5.7](https://arxiv.org/pdf/1808.03165v3#page=15). In his integer game the total weight is odd and the threshold is half the total rounded up. Both conventions at $q=1/2$ therefore give that same game. Its maximum normalized weight is $\Delta_k=2k/(4k^2+1)$, and the corollary gives $D\ge\sqrt{k}\,\Delta_k/2$ for $k\ge5$. Since $\Delta_k$ is of order $1/k$, this also gives a square-root lower bound for every small cap by taking $k=\lceil1/(2\delta)\rceil$. Below we prove a uniform upper bound and construct matching examples for each prescribed quota and cap.

## Reduction to the smaller quota

Reversing the order preserves the pivot label and interchanges weak crossing at $q$ with strict crossing at $1-q$. Indeed if $s$ is the preceding weight, then $s<q\le s+w_i$ is equivalent to $1-s-w_i\le1-q<1-s$. The reversed order is also uniform. We therefore work at $0<q\le1/2$ with either threshold convention until returning to the original quota.

## Upper bound

Let $\theta=\sqrt{\delta/q}$. Both vectors have nonnegative entries and sum to one, so $D(q,w)\le2$. This suffices for $\theta\ge1/256$. Assume henceforth $0<\theta\le1/256$.

The argument compares pivot probabilities and weights within successive weight ranges. To pass between ranges we control the pivot mass of the remaining voters even when their independent inclusion probabilities are slightly shifted. This control avoids a dependence on the smallest positive weight.

### 1. Finite differences of the threshold

Let $v(S)$ be the winning indicator and $H(S)=\max(w(S)-q,0)$. For any function on subsets set

$$
\Delta_i f(S)=f(S\cup\{i\})-f(S\setminus\{i\}),\qquad
D_A f=\sum_{i\in A}\Delta_i f.
$$

These operators commute, since inserting or deleting one label commutes with inserting or deleting a distinct one. Set

$$
J_A=D_A v,\qquad R_A=w(A)v-D_AH.
$$

We use $J_i,R_i$ for singleton sets. Pointwise, $J_i\ge0$ and $|R_i|\le w_i J_i$. In fact the hinge increment $\Delta_i H$ is zero if both coalitions lose and equals $w_i$ if both win. If adding $i$ changes the outcome, the increment lies in $[0,w_i]$, as does $w_iv(S)$. These observations include equalities at the quota. In particular, if $w_i\le d$ for $i\in U$ then

$$
|R_U|\le dJ_U.
\tag{1}
$$

Commutation cancels the two mixed differences of the hinge and gives, even when $A$ and $T$ overlap,

$$
w(T)J_A-w(A)J_T=D_A R_T-D_T R_A.
\tag{2}
$$

### 2. Averaging along a line

For independent inclusion probabilities $x_i$ let $E_x f$ denote the expectation of $f(S)$. It is the finite polynomial

$$
E_x f=\sum_{S\subseteq N} f(S)
\prod_{i\in S}x_i\prod_{i\notin S}(1-x_i).
$$

Pairing the two choices for label $i$ gives $\partial_i E_x f=E_x\Delta_i f$. Consequently, writing $p+a$ for the vector with coordinates $p+a_i$,

$$
\frac{d}{dp}E_{p+a}f=E_{p+a}D_N f.
\tag{3}
$$

The following identity is a special case of [Owen’s multilinear extension formula](https://doi.org/10.1287/mnsc.18.5.64). On the unshifted line $\phi_i=\int_0^1 E_p J_i\,dp$. Indeed one can generate a uniform order by assigning independent uniform arrival times on $[0,1]$. Given the arrival time $p$ of voter $i$, the other voters precede $i$ independently with probability $p$, and $J_i$ ignores membership of $i$. Equivalently, for each fixed set of $j$ predecessors among $m-1$ other labels, the integral of $p^j(1-p)^{m-1-j}$ is $j!(m-1-j)!/m!$ by integration by parts, exactly its order probability.

Put $I=[q/2,3q/2]$. Let $h$ be zero at the endpoints of $I$, one on $[3q/4,5q/4]$, and linear on each remaining interval. Define

$$
P_a(A)=\int_I h(p) E_{p+a}J_A\,dp,\qquad
\|a\|_\infty\le q/64.
$$

All coordinates of $p+a$ are strictly between zero and one on $I$. These integrals involve only piecewise polynomials. The set function $P_a$ is a nonnegative additive measure on the labels. By (3), the unweighted integral of $E_{p+a}J_N$ over $I$ is a difference of winning probabilities and hence at most one. Thus $P_a(N)\le1$. Also $P_0(A)\le\phi(A)=\sum_{i\in A}\phi_i$.

For the unshifted line the omitted mass satisfies

$$
1-P_0(N)
\le E_{3q/4}v+1-E_{5q/4}v\le32\theta^2.
\tag{4}
$$

The first inequality uses (3) on the interval where $h=1$. For the second, the random coalition weight at inclusion probability $p$ has mean $p$ and variance $p(1-p)\sum_iw_i^2\le p\delta$ by independence. Each event on the right requires a displacement of at least $q/4$ from its mean. The two second-moment bounds are $12\delta/q$ and $20\delta/q$.

Finally if $w_i\le d$ on $A$, (1) and integration by parts on the three linear pieces imply

$$
\left|\int_I h(p) E_{p+a}D_N R_A\,dp\right|
=\left|\int_I h'(p) E_{p+a}R_A\,dp\right|
\le 4d/q.
\tag{5}
$$

The internal endpoint terms cancel by continuity of $h$, and $h$ vanishes at the outer endpoints. We used $|h'|\le4/q$ on each open piece and the unweighted integral bound for $J_N$.

### 3. A finite product estimate for shifted probabilities

We first prove a deterministic inequality. For any finite family with $|y_i|\le1/6$,

$$
\prod_i(1+y_i)\ge 1+T,\qquad
T=\sum_i\left(y_i-\frac65 y_i^2\right).
\tag{6}
$$

Induct on the number of factors. The empty case is equality. In a nonempty family some $i$ satisfies $y_i T\ge0$. Otherwise every summand of $T^2=\sum_i(y_i T)(1-6y_i/5)$ would be negative. Apply induction after removing $i$ and multiply by $1+y_i$. The resulting lower bound minus $1+T$ is

$$
y_iT+\frac15 y_i^2(1+6y_i)\ge0.
$$

Fix $0<t\le\theta$, set $d=qt^2$ and $\lambda=qt/4$, and suppose $d|B|\le4$. For $x_i=p+a_i$ on the paths above, define the score of a configuration $S$ by

$$
Z_i=\begin{cases}
1/x_i & i\in S,\\
-1/(1-x_i)& i\notin S,
\end{cases}
\qquad Z_B=\sum_{i\in B}Z_i.
$$

The probabilities of the same configuration after shifting $x$ by $\pm\lambda\mathbf1_B$ are its original probability multiplied by

$$
L_\pm=\prod_{i\in B}(1\pm\lambda Z_i).
$$

To bound both signs of the score at a common $p$, put $u=1/(p-q/64)$ and $v_*=1/(1-p-q/64)$. Since $p(1-p)$ is concave, its minimum on $I$ is at an endpoint and is at least $3q/8$ for $q\le1/2$. Hence

$$
(p-q/64)(1-p-q/64)
=p(1-p)-q/64+(q/64)^2\ge q/3.
$$

In particular $u,v_*\ge1$ and $uv_*\le3/q$. From $-v_*\le Z_i\le u$ we have $Z_i^2\le(u-v_*)Z_i+uv_*$. Summing and using $|u-v_*|\le3/q$ gives

$$
\lambda^2\sum_{i\in B} Z_i^2
\le\frac{3\lambda}{q}\lambda |Z_B|
+\frac{3\lambda^2}{q}|B|
\le\frac{3t}{4}\lambda |Z_B|+\frac34.
$$

Also $|\lambda Z_i|\le3t/4\le1/6$. Choose the sign in (6) with $y_i=\pm\lambda Z_i$ so that their sum equals $\lambda |Z_B|$. Since $t\le1/256$, the corresponding product is at least

$$
1-\frac65\frac34+\left(1-\frac65\frac{3t}4\right)\lambda |Z_B|
\ge \frac9{10}\lambda |Z_B|.
$$

Both products are nonnegative. It follows that

$$
\frac9{10}\lambda |Z_B|\le L_++L_-.
\tag{7}
$$

Differentiating the finite product formula for $E_x f$ gives $E_xD_Bf=E_x[Z_Bf]$. Thus for any $U$ with $w_i\le d$ on $U$, (1) and (7) imply

$$
|E_xD_B R_U|
\le \frac{10d}{9\lambda}
\left(E_{x+\lambda\mathbf1_B}J_U+E_{x-\lambda\mathbf1_B}J_U\right).
$$

In particular, if $P_b(U)\le M$ at both shifts $b=a\pm\lambda\mathbf1_B$ and these shifts are admissible, integration gives

$$
\left|\int_I h(p) E_{p+a} D_B R_U\,dp\right|
\le9t M.
\tag{8}
$$

Indeed $20d/(9\lambda)=80t/9\le9t$. The score identity here uses the fixed subset function $R_U$. It allows $B$ and $U$ to intersect without any conditioning on their common labels.

### 4. Comparison at one weight scale

At scale $t$ write

$$
T=T(t)=\{i:w_i\le qt^2\},\quad T'=T(t/2),\quad
B=T\setminus T',\quad L=N\setminus T,\quad W=w(T).
$$

Suppose $P_b(T)\le M$ for every $\|b\|_\infty\le qt/2$. For any $A\subseteq B$ and $\|a\|_\infty\le qt/4$, we claim

$$
|W P_a(A)-w(A)P_a(T)|\le18t M+4t^2.
\tag{9}
$$

Indeed each member of $A$ or $L$ has weight greater than $d/4$, so $d|A|\le4$ and $d|L|\le4$. Replace $D_T$ by $D_N-D_L$ in (2). Apply (8) to $D_A R_T$ and $D_L R_A$ using $P_b(A)\le P_b(T)$. Each of the four required shifts lies in the larger cube since $\lambda=qt/4$, and $qt/2\le q/64$. The remaining term $D_N R_A$ costs at most $4t^2$ by (5). This proves (9).

### 5. Controlling the remaining mass

Start at $t=\theta$ and repeatedly halve $t$ until $W\le80\theta$. This takes finitely many steps since $W\le |N|qt^2$, even if there are zero weights. At each visited scale, including the last, we have

$$
P_a(T)\le W+80(\theta-t)
\quad\text{for every }\|a\|_\infty\le qt/2.
\tag{10}
$$

Initially $T=N$ and $P_a(N)\le1$. At any scale before stopping, $W>80\theta$, so (10) gives $P_a(T)\le 2W$ in the entire cube. Apply (9) with $M=2W$ and divide by $W$. Throughout the next cube $\|a\|_\infty\le qt/4$, for every $A\subseteq B$ we obtain

$$
\left|b_a(A)\right|\le40t,\qquad
b_a(A)=P_a(A)-\frac{w(A)}W P_a(T),
\tag{11}
$$

since $36t+4t^2/W\le40t$. Write $W'=w(T')$. Subtracting the estimate for the whole band $B$ gives

$$
P_a(T')\le\frac{W'}{W}P_a(T)+40t
\le W'+80(\theta-t/2).
$$

This proves the induction.

### 6. All subsets and total distance

Fix $E\subseteq N$ and write $P=P_0$. At each visited scale let $\alpha_t=w(E\cap T)/W$ if $W>0$ and zero otherwise. Set

$$
e_t=P(E\cap T)-\alpha_t P(T).
$$

Before stopping let $C=E\cap B$, $\alpha'=\alpha_{t/2}$. By additivity and $\alpha_t W=w(C)+\alpha' W'$,

$$
e_t-e_{t/2}=b_0(C)-\alpha' b_0(B)
=(1-\alpha')b_0(C)-\alpha' b_0(B\setminus C).
$$

The identity holds also when $W'=0$. Since $0\le\alpha'\le1$, (11) bounds the absolute increment by $40t$. At the last scale, both terms defining $e_t$ lie in $[0,P(T)]$, giving $|e_t|\le160\theta$ by (10). The sum of all visited scales is at most $2\theta$, hence

$$
|P(E)-w(E)P(N)|=|e_\theta|\le240\theta.
$$

The omitted measure $\nu=\phi-P$ is nonnegative. The difference between $\phi(E)-w(E)$ and $e_\theta$ is $\nu(E)-w(E)\nu(N)$, of magnitude at most $\nu(N)\le32\theta^2$ by (4). Take $E=\{i:\phi_i>w_i\}$. The positive and negative deviations have equal totals in absolute value, giving

$$
D(q,w)=2(\phi(E)-w(E))
\le 2(240\theta+32\theta^2)\le512\theta.
$$

This proves the upper bound after the quota reduction.

## Lower bound

Return to the original quota $q$ and write $\mu=\min(q,1-q)$. We construct an electorate at quota $\mu$ that works for both crossing conventions. The same weights therefore work at $q$.

### 1. The electorate

Set

$$
\gamma=\min(\delta,1/4),\qquad q'=\frac{\mu}{1-\gamma}\le\frac23,\qquad
k=3+\left\lceil\frac{\mu}{\delta}\right\rceil,\qquad r=2k+1.
$$

Take the largest even integer $n$ strictly below $r/q'$ and put

$$
n=2\left\lceil\frac{r}{2q'}\right\rceil-2,\quad
z=\frac{r}{q'}-n,\quad \varepsilon=\frac1{1024k},\quad c=\frac{\mu}{r}.
$$

We have $k\ge4$, $0<z\le2$ and $n\ge r/q'-2\ge3k-1/2$, so $n\ge3k$. Use two distinguished extra voters with weights $\gamma$ and $cz$, together with $n/2$ high voters of weight $c(1+\varepsilon)$ and $n/2$ low voters of weight $c(1-\varepsilon)$. All weights are positive and their sum is

$$
\gamma+c(n+z)=\gamma+\frac{\mu}{q'}=1.
$$

Every weight except the first is at most $2c$. Since $k\ge\mu/\delta$, $2c\le\mu/k\le\delta$. Also $2c\le1/r\le1/9<1/4$. Thus the maximum is exactly $\gamma$.

### 2. Comparing two voters

Fix a high label $H$ and a low label $L$. Permuting equal-weight labels preserves the uniform order law, so their powers $\phi_H,\phi_L$ are constant within their respective classes. For each $j=0,\ldots,n$ let $S_j$ be a uniform $j$-subset of the other $n$ voters. For the winning indicator $v$ at $\mu$,

$$
\phi_H-\phi_L
=\frac1{n+1}\sum_{j=0}^n E\big[v(S_j\cup\{H\})-v(S_j\cup\{L\})\big].
$$

This is the pair comparison in [Oren, Filmus, Zick and Bachrach, Lemma 4.1](https://arxiv.org/pdf/1408.0442#page=6). For completeness, fix a $j$-subset $S$ of those $n$ voters. In the two pivot sums, group the terms having $S$ as predecessors other than $H,L$. If the other distinguished label is absent, the difference of marginal contributions is $v(S\cup\{H\})-v(S\cup\{L\})$. If it is present, the same difference remains because the two terms at $S\cup\{H,L\}$ cancel. The two permutation coefficients sum to

$$
\frac{j!(n+1-j)!+(j+1)!(n-j)!}{(n+2)!}
=\frac1{(n+1)\binom nj}.
$$

Every difference in the sum is nonnegative. Keep just the term $j=2k$. In that term the probability that **both extra labels are absent** is

$$
\frac{\binom{n-2}{2k}}{\binom n{2k}}
=\frac{n-2k}{n}\frac{n-1-2k}{n-1}\ge\frac1{16}.
$$

Indeed $n\ge3k$ and $k\ge4$ give $3(n-1)\ge8k$, so each fraction is at least $1/4$.

Conditional on their absence there are $a=n/2-1$ available voters of each ordinary type, and the selected $2k$-set is uniform among these $2a$ voters. In particular $a-k\ge1$. The probability of exactly $k$ labels of each type is

$$
p=\frac{\binom ak^2}{\binom{2a}{2k}}
=\frac{\binom{2k}k\binom{2(a-k)}{a-k}}{\binom{2a}a}.
$$

On this event the coalition weighs $2kc$. Adding $H$ raises the weight to $c(r+\varepsilon)>\mu$. Adding $L$ gives $c(r-\varepsilon)<\mu$. This comparison is strict on both sides and applies under either convention. We have proved

$$
\phi_H-\phi_L\ge\frac{p}{16(n+1)}.
$$

### 3. The central probability

Write $b_j=\binom{2j}j/4^j$. These numbers are positive and decreasing since $b_{j+1}/b_j=(2j+1)/(2j+2)$. Also $4j b_j^2\ge1$ for $j\ge1$. Indeed $b_1=1/2$ and

$$
4(j+1)b_{j+1}^2-4j b_j^2=\frac{b_j^2}{j+1}\ge0.
$$

The powers of four cancel in $p=b_k b_{a-k}/b_a$. Since $a-k\le a$, we have $p\ge b_k$ and hence $4k p^2\ge1$. Thus $p\ge1/(2\sqrt k)$.

### 4. Distance and uniformity

The ordinary voters alone contribute at least the difference of the high and low signed deviations. It follows that

$$
\begin{aligned}
\|\phi-w\|_1
&\ge\frac n2\left(\phi_H-\phi_L-2c\varepsilon\right)\\
&\ge\frac{n}{64(n+1)\sqrt k}-nc\varepsilon\\
&\ge\frac1{128\sqrt k}-\frac1{1024k}
\ge\frac7{1024\sqrt k}.
\end{aligned}
$$

Here $n/(n+1)\ge1/2$ and $nc\le1$. Finally $k\le4+\mu/\delta\le5\max(1,\mu/\delta)$. Since $7\ge2\sqrt5$, the last expression is at least $\rho(q,\delta)/512$. This proves the theorem. ∎
