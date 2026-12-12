# Computing Lindahl prices for separable piecewise-linear public goods

[Question, prior work and checks](README.md) · [Finite certificates](FINITE.md) · [Directed search](LINE.md)

## 1. Problem and theorem

There are $N\ge1$ participants and $m\ge1$ projects. Participant $i$ has budget $b_i>0$ and $B=\sum_i b_i$. Funding one unit of any project costs one. Utilities are

$$
u_i(x)=\sum_j f_{ij}(x_j),\qquad 0\le x_j\le B,
$$

where each component starts at zero and has finitely many nonnegative, nonincreasing slopes. Budgets, lengths and slopes are explicit rationals. Encode rationals as reduced fractions with a binary integer numerator and a positive binary denominator, without redundant padding. For each project take the sorted distinct positive right endpoints of the supplied segments over all participants, including $B$. Keep an endpoint even when two consecutive slopes agree. This fixes the [common table](FINITE.md#1-fixing-the-common-table) for the size limits below. Individual lists may be padded by zero lengths at the end. The [complete string format](LINE.md#1-which-strings-count) fixes the field order, decoding and behavior on malformed inputs.

We apply [Kroer and Peters, Definition 6](https://arxiv.org/pdf/2503.16414v3#page=28) on the component domains of [§5.6](https://arxiv.org/pdf/2503.16414v3#page=32). Given a positive rational $\varepsilon$ whose encoding counts toward the input length, find a rational allocation and price pair $(x,p)$ subject to the numerator and denominator bounds of §4 and the following conditions.

* $x\in[0,B]^m$, $\sum_j x_j\le B+\varepsilon$ and $p_{ij}\ge0$,
* $p_i\cdot x\le b_i$ for each $i$,
* $u_i(y)\le u_i(x)+\varepsilon$ for **every** $y\in[0,B]^m$ with $p_i\cdot y\le b_i$,
* $\sum_i p_{ij}\le1$ and $x_j(1-\sum_i p_{ij})\le\varepsilon$ for each $j$.

Thus a participant faces one price per original project across all its segments. A personal alternative has no aggregate budget constraint. The final product inequality includes unfunded projects. Section 4 gives a concrete polynomial output bound.

**Theorem.** This search problem is PPAD-complete. It remains so with $\varepsilon=10^{-40}/N$, at most one kink per component, all kinks at 1, and budgets and slopes drawn from fixed finite sets of rational numbers. The hard instances are well-behaved in the sense of §5.6. Each participant values at most three projects and each project is valued by at most five participants.

Even reporting just the funding levels to within $1/100$ in each coordinate of **one** qualifying allocation is PPAD-hard on this family. For this last assertion the underlying pair may be real, and the reporting algorithm need not produce prices. For a concrete output convention, report integers from zero to $\lceil 100B\rceil$ in units of one hundredth, where $B$ is the total budget of the instance being reported. Rounding a qualifying allocation to the nearest hundredth supplies such a report. The decoder also works for arbitrary rational reports of polynomial length within the same tolerance. We claim completeness for the pair problem.

[Section 9](#9-fixed-additive-error) also gives PPAD-completeness for every fixed positive rational additive error, preserving the budgets, slopes and unit breakpoints but allowing the support sizes to grow.

The lower bound encodes a threshold game. At an edge from $u$ to $v$, one buyer's spending on the edge depends on the funding of $u$. A second buyer covers the difference and spends what remains on projects at $v$. The latter buyer's marginal price at $v$ then carries the signal from $u$. We first prove existence and the computational upper bound, so that the reduction applies to a total search problem.

## 2. A continuous map with one price per project

Write $k$ for the largest segment count. After subdivision, pad shorter project lists by repeating $B$ with zero lengths and the final left slope. Compute $W$ on this common table. Denote the lengths by $\ell_{jt}$ and slopes by $w_{ijt}$, where $\sum_t\ell_{jt}=B$. Put

$$
b=\min_i b_i,\quad W=\max_{ijt}w_{ijt},\quad
U=mBW,\quad L=\frac{2(U+1)}{b}.
$$

Use independent fills $0\le y_{ijt}\le\ell_{jt}$, multipliers $0\le\lambda_i\le L$, and a nonnegative price column $p_{\cdot j}$ of sum one for every project. Define

$$
Y_{ij}=\sum_t y_{ijt},\qquad
V_i(y_i)=\sum_{jt}w_{ijt}y_{ijt},\qquad
C_i=p_i\cdot Y_i .
$$

For any $a\in[0,B]^m$, the maximum of $V_i$ over fills with totals at most $a$ is $u_i(a)$. Indeed, on each project fill in segment order up to $a_j$. Up to the first partially filled or empty segment, any competing fill has only deficits on the preceding segments. After that position it has only surpluses. The slope there bounds the lost value from below per unit and the gained value from above per unit. The total surplus cannot exceed the total deficit. If every segment is full, use nonnegativity. This also proves the assertion with zero slopes, ties, exact breakpoints and padding.

Write $[t]_+=\max(t,0)$ and $\Pi_h(t)=\min(h,[t]_+)$. Update all coordinates simultaneously from the old state by

$$
\begin{aligned}
y'_{ijt}&=\Pi_{\ell_{jt}}(y_{ijt}+w_{ijt}-\lambda_i p_{ij}),\\
\lambda'_i&=\Pi_L(\lambda_i+C_i-b_i),\\
p'_{ij}&=p_{ij}+\frac1{NB}
\sum_a\big(p_{aj}[Y_{ij}-Y_{aj}]_+
             -p_{ij}[Y_{aj}-Y_{ij}]_+\big).
\end{aligned}
$$

Each price transfer has an equal incoming and outgoing term in the column sum. The total sent by $i$ is at most $p_{ij}$ because all amounts lie in $[0,B]$. The update is therefore a continuous self-map $T$ of a nonempty compact convex product of boxes and simplices.

Its sup-norm Lipschitz constant is at most

$$
\Lambda=\max\{2+L,\ 1+m(B+k),\ 3+4k/B\}.
$$

In fact, a state change of size $\delta$ moves each total by at most $k\delta$. The product $\lambda_i p_{ij}$ moves by at most $(1+L)\delta$ and a cost term $p_{ij}Y_{ij}$ by at most $(B+k)\delta$. Clipping is nonexpansive. Each of the two products per summand in the transfer moves by at most $(B+2k)\delta$. Summing, dividing by $NB$ and adding the old price gives the last bound.

## 3. From a small residual to affordable funding

Set

$$
\begin{aligned}
D_*&=m+2/L,& A_*&=2+D_* U/b,\\
F&=mk(B+W+L)+(L+mB+B)+NB,\\
\eta&=\min(1,\varepsilon/A_*),& \rho&=\eta/F .
\end{aligned}
$$

Suppose the current state $s$ belongs to the product and $\|T(s)-s\|_\infty\le\rho$. Take $z_j=\max_i Y_{ij}$. We will return the **old** prices and

$$
x=\beta z,\qquad \beta=\frac{b}{b+D_*\eta}.
$$

For $q,q'\in[0,h]$ with $q'=\Pi_h(q+g)$ and $|q'-q|\le\rho$, every $r\in[0,h]$ satisfies

$$
g(r-q)\le \rho(h+|g|).
$$

Indeed $(q+g-q')(r-q')\le0$ by the three clipping cases. Expand $r-q$ about $q'$ to obtain the bound. Applying this to all fill coordinates of buyer $i$, and separately to the multiplier coordinate, gives

$$
\begin{aligned}
V_i(a)-V_i(y_i)-\lambda_i(p_i\cdot Y(a)-C_i)&\le\eta,\\
(C_i-b_i)(\mu-\lambda_i)&\le\eta
\end{aligned}
$$

for any fill $a$ with project totals $Y(a)$ and $0\le\mu\le L$. The respective error bounds before relaxing to $\eta$ are $mk(B+W+L)\rho$ and $(L+mB+B)\rho$. A third bound follows by choosing an index $u$ with $Y_{uj}=z_j$. That index sends nothing, so

$$
p_{ij}(z_j-Y_{ij})\le
\sum_a p_{aj}(z_j-Y_{aj})=NB(p'_{uj}-p_{uj})\le NB\rho\le\eta .
$$

The zero fill in the first inequality gives $\lambda_i C_i\le U+\eta$. If $C_i>b_i$ then $\lambda_i\le (U+1)/b=L/2$. Taking $\mu=L$ therefore yields $C_i\le b_i+2\eta/L$, an inequality that also holds without overdraft. Summing the third bound gives $p_i\cdot z\le b_i+D_*\eta$. Since $b\le b_i$, the announced scaling gives $p_i\cdot x\le b_i$. Summing over participants yields $\sum_j x_j\le B$ by the unit column sums.

For an affordable alternative take its prefix fill in the first test and $\mu=0$ in the second. Its value is at most $V_i(y_i)+\lambda_i(b_i-C_i)+\eta\le V_i(y_i)+2\eta$. The fill $\beta y_i$ fits under $x$, so $u_i(x)\ge\beta V_i(y_i)$. Regret is at most

$$
2\eta+(1-\beta)U\le A_*\eta\le\varepsilon .
$$

This proves all four requirements, even with exact column sums and exact total feasibility. At a fixed point the same argument uses $\rho=\eta=0$ and $\beta=1$. Brouwer's fixed-point theorem thus gives an exact real equilibrium.

## 4. Binary encoding and PPAD membership

The common subdivision and the product in §2 have polynomial description length. All constants displayed so far have polynomial binary length, including the reciprocals of positive tolerances. The map uses rational arithmetic, comparisons and sums of polynomially many terms with bounded multiplicative depth. One evaluation on a rational input takes polynomial time, including the bit cost of exact sums. The Lipschitz bound gives polynomial continuity in the binary-precision sense.

Apply the weak fixed-point theorem of [Chen, Paparas and Yannakakis, Definitions 6.4, 6.6–6.7 and Theorem 6.8](https://www.cs.columbia.edu/~paparas/a20-chen.pdf#page=44), following [Etessami and Yannakakis, §2.3, Proposition 2(2)](https://www.pure.ed.ac.uk/ws/portalfiles/portal/14011363/nash_focs07_full_j_spec_issue_sub.pdf#page=17). The grid reduction supplies a polynomial-bit rational point in the product. The retraction can change the denominators. We need a point of residual at most $\rho/2$, with no bound on its distance to a particular fixed point.

For clarity the reduction also works directly on a cube. Let $H=\max(1,B,L)$ and let $d_0$ be the number of state coordinates. Retract $[0,H]^{d_0}$ onto the product by clipping fill and multiplier coordinates. For each nonnegative price column $v$, put $S=\sum_i v_i$ and $D=\max(1,S)$. Return

$$
P_i(v)=v_i/D+(D-S)/N.
$$

This fixes unit columns and always gives nonnegative entries summing to one. Comparing two columns $v,w$, the difference of the quotient terms is at most $|v_i-w_i|+|D-D'|$ because $w_i\le D'$ and $D\ge1$. The identity

$$
|D-D'|+|(D-S)-(D'-S')|=|S-S'|
$$

follows by splitting at one. Thus the full retraction $P$ is $(1+N)$-Lipschitz. The unit cube map $w\mapsto T(P(Hw))/H$ has Lipschitz bound $(1+N)\Lambda$. Applying $P$ to both sides after rescaling shows that a sup-norm residual at most $\rho/(4NH)$ gives product residual at most $\rho/2$, since $1+N\le 2N$. Changes between the usual finite-dimensional norms cost at most a polynomial dimension factor. The [finite certificate](FINITE.md#3-a-finite-witness) gives a second proof of the residual guarantee.

Alternatively, [the oriented grid construction](LINE.md#2-a-directed-graph-of-simplices) gives an explicit End-of-Line reduction. Each solution produces a completely labeled cell at the required resolution. Both upper arguments use the same output convention. Take

$$
Q=\left\lceil\frac{2N(1+\Lambda)}{\rho}\right\rceil.
$$

Round fills, multipliers and every price down to multiples of $1/Q$. Add each column’s shortfall from one to the price of a designated buyer. This stays in the product and moves by at most $N/Q$, so the residual rises by at most $(1+\Lambda)N/Q\le\rho/2$. Apply §3. If $\beta=a/e$ in lowest terms, the reduced output denominators are at most $eQ$ and numerators at most $\lceil\max(1,B)eQ\rceil$. These bounds have [polynomially many bits](FINITE.md#4-sizes-and-reductions) and are the output limits in §1. Well-formedness is polynomial-time decidable. If the search relation is defined on all strings, assign a fixed dummy answer to malformed inputs. The same rounding applied to an exact fixed point proves existence of a short rational answer independently of the complexity theorem.

Given a proposed rational pair, verify demand by fractional knapsack. Take free segments first, then spend the individual budget by decreasing slope divided by price. Within a project the segments have the same price, so ties can be resolved in prefix order. Moving spending from a lower ratio to any available higher ratio strictly increases utility, proving optimality. Equivalently, the [finite dual test](FINITE.md#2-an-exact-demand-test) compares a list of rational bounds, one for each positive-price ratio and one for zero. This verifies all inequalities exactly in polynomial time. It completes the membership argument, including for $\varepsilon=10^{-40}/N$.

## 5. Encoding a threshold game

For a directed graph with in-degree and out-degree at most two, seek numbers $y_v\in[0,1]$ such that, with $s_v=\sum_{u\to v}y_u$,

$$
s_v<0.4\ \Longrightarrow\ y_v\ge0.9,\qquad
s_v>0.6\ \Longrightarrow\ y_v\le0.1 .
$$

This is the $0.1$ threshold game of [Deligkas, Fearnley, Hollender and Melissourgos, Definition 6](https://arxiv.org/pdf/2209.15149v3#page=40) and [Theorem 4.23](https://arxiv.org/pdf/2209.15149v3#page=41). Their theorem gives unconditional PPAD-completeness with both degree bounds.

Index edges by ordered pairs. For every original vertex $v$ add a fresh directed two-cycle $a_v\leftrightarrow b_v$. Add $v\to a_v$ precisely when $v$ is a sink. Include one extra disjoint two-cycle, giving $3|V|+2$ vertices even if the original vertex set $V$ is empty. This preserves both degree bounds, creates no sinks and leaves every original incoming neighborhood unchanged. A solution restricts to the original graph.

Let $n$ and $l$ be the numbers of vertices and edges after padding. There are $N=n+2l$ buyers and $2n+l$ projects. Denote the levels of two projects at $v$ by $x_v,r_v$ and the level of an edge project by $q_e$. The large project $r_v$ will absorb spending. Write $z$ for the full allocation. Use constants

$$
R=10^9,\qquad c=10^{-6},\qquad d=10^{-3},\qquad M(a)=\min(a,1),
$$

and set $A_v=1-c\deg^+(v)+cd(1/2-3\deg^-(v))$. For each vertex and edge $e=(u,v)$ use the following buyers. Unlisted components are zero.

| Buyer | Budget | Utility |
|---|---:|---|
| $P_v$ | $R$ | $r_v+A_v M(x_v)$ |
| $K_e$ | $1-c$ | $q_e+c x_u$ |
| $H_e$ | $4c$ | $5 M(q_e)+r_v/R+d M(x_v)$ |

Here $0<A_v<2$. Each buyer has a strictly positive slope on one project throughout $[0,B]$, so positively valued segments have total length at least $B$. This implies [well-behavedness in §5.6, p. 33](https://arxiv.org/pdf/2503.16414v3#page=33). Every project has a full-length supporter, using an outgoing $K_e$ for $x_v$. The only buyers valuing $x_v$ are $P_v$, the outgoing $K_e$ and the incoming $H_e$. This proves the support bounds in §1. Degrees range from zero to two, so budgets and slopes belong to fixed finite sets. The total budget is $B=nR+l(1+3c)$. All common lengths and $\varepsilon=10^{-40}/N$ have $O(\log(N+1))$ bits.

We prove the decoding for **every** qualifying real pair at any $0\le\varepsilon\le10^{-40}/N$. Below, use

$$
\gamma=2R\varepsilon,\qquad D=10^{-30},\qquad \tau=10^{-13}.
$$

In particular $N\gamma\le D$. This aggregate error bound matters because even a buyer with zero value for a project may pay something toward it.

## 6. Price estimates from approximate demand

Each $P_v$ can afford $R$ units of $r_v$ alone since every price is at most one. Demand implies $r_v\ge R-A_v-\varepsilon\ge R-3$. For every project there is a *different* reservoir with this lower bound. The total budget constraint then gives $z_j+1\le B$ for every project $j$.

Fix a buyer, writing $b_i$ for the budget, $C(y)=p_i\cdot y$ and $a=u_i(z)+\varepsilon$. There exists $\lambda_i\ge0$ such that

$$
u_i(y)-a\le\lambda_i(C(y)-b_i)\qquad (y\in[0,B]^m).
$$

Indeed take the supremum of zero and the ratios $(u_i(y)-a)/(C(y)-b_i)$ over points strictly above budget. For any point strictly below budget its corresponding ratio is nonnegative and bounds every above-budget ratio from above. To see this, mix the two points to cost exactly $b_i$ and use concavity and the demand bound there. The zero bundle supplies a finite upper bound. Multiplying by the signed denominator proves the inequality on both sides, and demand handles equality.

Increase by one the project where the buyer has full-length slope at least $1/R$. Using exact affordability at $z$ and the price upper bound in the last inequality gives $\lambda_i\ge 1/R-\varepsilon\ge1/(2R)$. Put $t_i=1/\lambda_i$. Then

$$
b_i+t_i(u_i(y)-u_i(z))\le C(y)+\gamma . \tag{1}
$$

Keeping the levels of the valued projects and dropping all other projects in (1) shows that total spending on valued projects is in $[b_i-\gamma,b_i]$. In particular the **sum** of payments on all unvalued projects by this buyer is at most $\gamma$.

Changing only coordinate $j$ to $a'$ in (1) and using affordability gives, for $w=z_j$, $p=p_{ij}$ and $f=f_{ij}$,

$$
t_i(f(a')-f(w))-p(a'-w)\le\gamma . \tag{2}
$$

Taking $a'=0$ gives $pw\le t_i f(w)+\gamma$. On a linear component of slope $s$, taking $a'=w+1$ gives $p\ge t_i s-\gamma$. If $w>1$ and the slope above 1 is $s$, taking $a'=1$ gives $(p-t_i s)(w-1)\le\gamma$. For $w<1$ the same test gives $p\ge t_i s_0-\gamma/(1-w)$ with $s_0$ the slope below 1. The total payments on any project of level $w$ lie in $[w-\varepsilon,w]$.

### Reservoirs and upper bounds on project levels

The only contributors to $r_v$ who value it besides $P_v$ are at most two incoming $H_e$. They have total budget at most $8c$. All buyers who do not value it pay at most $D$ in total. Consequently

$$
R-3\le r_v\le R+8c+D+\varepsilon\le R+1,
\qquad r_v-\varepsilon\le t_{P_v}r_v+\gamma+8c+D.
$$

The linear price lower bound gives $t_{P_v}\le1+\gamma$. Combining yields $|t_{P_v}-1|\le10^{-14}$. Likewise $t_{K_e}\le1+\gamma$ on $q_e$. On $r_v$, buyer $H_e$ pays at most $4c$, so

$$
t_{H_e}\le R\left(\frac{4c}{R-3}+\gamma\right)\le5c .
$$

Both $x_v$ and $q_e$ are at most $1+\tau$. Suppose one has level $w>1+\tau$. Its price sum is at least $1-\varepsilon$. For $x_v$, sum the above-kink inequality from (2) over buyers. Only outgoing $K_e$ have positive slopes there, so

$$
(1-\varepsilon-2c(1+\gamma))(w-1)\le D .
$$

For $q_e$, retain the actual price of $K_e$, which is at most $(1-c)/w\le1-c$ by affordability. Every other buyer has zero slope there, giving $(c-\varepsilon)(w-1)\le D$. Both coefficients exceed $c/2$ and $(c/2)\tau>D$, a contradiction.

## 7. The edge calculation

Consider $e=(u,v)$. Abbreviate $x=x_u$, $q=q_e$, $r=r_v$, $k=t_{K_e}$ and $t=t_{H_e}$. Write $a,b'$ for $K_e$'s payments on $q,x$ and $f,g,j$ for $H_e$'s payments on $q,r,x_v$, respectively. All are nonnegative. By §6,

$$
\begin{aligned}
1-c-D&\le a+b'\le1-c,\\
4c-D&\le f+g+j\le4c,\\
q-2D&\le a+f\le q .
\end{aligned} \tag{3}
$$

The last inequality uses $\varepsilon\le D$ and the bound on payments from buyers who do not value $q$. The component tests give

$$
\begin{aligned}
(k-D)q&\le a\le kq+D,\\
(kc-D)x&\le b'\le kcx+D,\\
(t/R-D)r&\le g\le (t/R)r+D,\qquad 0\le j\le td+D .
\end{aligned} \tag{4}
$$

The upper bound on $b'$ and the first line of (3) imply

$$
a\ge 1-c-2D-(1+D)c(1+\tau)\ge1-2.001c .
$$

Thus $q\ge a$, $f\le 2.001c+\tau$, and $(a-D)/(1+\tau)\le k\le1+D$ gives $|k-1|\le2.01c$. Put $E=c/100000$. Since $R-3\le r\le R+1$ and $t\le5c$, (4) yields $|g-t|\le 15c/R+D(R+1)\le E$.

**The edge level is pinned near 1.** If $q<1-\tau$, the below-kink test gives $f\ge(5t-10^{-16})q$ since $D/\tau\le10^{-16}$. But (3)–(4) imply

$$
(1+d)t\ge4c-2D-f-E\ge4c-2D-2.001c-\tau-E .
$$

Hence $5t-10^{-16}\ge9c$, forcing $f\ge9c(1-2.001c)>2.001c+\tau$. This is impossible, so $|q-1|\le\tau$.

Now $0\le x-M(x)\le\tau$. Using (4) and the bound on $k$ gives

$$
|b'-cM(x)|\le D(1+\tau)+c\big(2.01c(1+\tau)+\tau\big)\le E .
$$

Subtract the first payment sum in (3) from the third, then add $b'$. This gives $|f-c(1+M(x))|\le\tau+3D+E$. Finally $|g-t|\le E$, $j\le5cd+D$ and $H_e$'s budget in (3) give

$$
|t-c(3-M(x))|\le\tau+5D+2E+5cd\le0.006c . \tag{5}
$$

This argument includes $q=1$. It requires no choice of derivative at a kink.

## 8. Recovering the game

Let $y_v=M(x_v)$ and $s_v=\sum_{u\to v}y_u$. At $x_v$ consider the sum of below-kink slopes multiplied by the individual $t_i$,

$$
S_v=A_v t_{P_v}+c\sum_{e\text{ out of }v}t_{K_e}
                    +d\sum_{e\text{ into }v}t_{H_e}.
$$

Substitute the bounds from §§6–7. The outgoing constant cancels the out-degree term in $A_v$, and the $3c$ in (5) cancels the in-degree term after multiplication by $d$. Thus

$$
\left|S_v-\left(1+cd(1/2-s_v)\right)\right|
\le 2\cdot10^{-14}+2(2.01)c^2+2(0.006)cd
<0.02cd .
$$

If $x_v\le0.95$, the test at 1 in (2) gives $S_v\le1+20D$ after summing prices. If $x_v\ge0.05$, the payment upper bounds give $x_v-\varepsilon\le S_v x_v+D$, since each component value is at most the initial slope times $x_v$. Since $\varepsilon\le10^{-40}\le D/20$, this gives $S_v\ge1-(D+\varepsilon)/0.05\ge1-21D$. As $0.03cd>21D$, we obtain

$$
s_v<0.45\ \Longrightarrow\ x_v>0.95,\qquad
s_v>0.55\ \Longrightarrow\ x_v<0.05 .
$$

Given rational reports within $0.01$ of the same allocation's vertex coordinates, clip them to $[0,1]$. Their distances to $y_v$ are at most $0.01$ and each incoming sum changes by at most $0.02$. A reported sum below $0.4$ therefore forces a reported value above $0.94$. A sum above $0.6$ forces a value below $0.06$. These implications suffice for the threshold game, including at the allowed error endpoints. Rounding the clipped outputs once more to the nearest hundredth, if desired, keeps each coordinate within $0.015$ of its original value and each incoming sum within $0.03$.

The graph padding, rational market construction, clipping and restriction all take polynomial time. Only the allocation is read. This proves the lower bound and, with §4, PPAD-completeness of the pair problem. In particular a polynomial-time procedure that returned such approximations to an exact equilibrium would also solve the threshold game.

## 9. Fixed additive error

**Stronger conclusion.** For every fixed positive rational error $e$, including $e=1$, the pair problem is PPAD-complete even with the same finite sets of individual budgets and slopes and the same unit breakpoints. The coarse allocation lower bound persists. We give up the degree bounds of three and five in this conclusion.

Let $N$ and $B$ still refer to the **base** market in §5. Choose a positive integer $r$ so that

$$
\delta=e/r,\qquad N^3\delta\le 10^{-70}.
$$

For example use $r=\lceil10^{70}e\rceil N^3$. At $e=10^{-70}$ this is simply $N^3$. Make $r$ copies of every participant and every project. Each copy of $i$ has unchanged budget $b_i$. Every project copy is valued by the same component $f_{ij}$, extending its last segment to the new total budget $rB$. Thus the utility of each copy of $i$ at the full replicated allocation $z$ is $\sum_{j,l} f_{ij}(z_{jl})$. Each participant still has a positive slope on a project over the entire new box length, so well-behavedness is preserved.

Let $z_{jl}$ and $p_{ik,jl}$ be the allocation and prices of an answer at tolerance $e$. The proof will only use the box, aggregate funding bound, nonnegative prices with column sums at most one, and the bound on gains from affordable deviations. Define

$$
Z_j=\frac1r\sum_l z_{jl},\qquad
P_{ij}=\frac1r\sum_{k,l}p_{ik,jl}.
$$

In the second formula prices are **summed** over project copies and **averaged** over buyer copies. Thus $\sum_iP_{ij}\le1$ and $\sum_j Z_j\le B+\delta$. For any $y\in[0,B]^m$ with $P_i\cdot y\le b_i$, at least one copy of $i$ can afford the alternative that sets every copy of $j$ to $y_j$. Indeed its mean cost over buyer copies is $P_i\cdot y$. Apply that buyer's demand test and then concavity to get

$$
r u_i(y)\le\sum_{j,l}f_{ij}(z_{jl})+e\le r u_i(Z)+e .
$$

For this calculation $u_i$ uses the extended components. As in §6 each reservoir owner can test $R$ units of its reservoir alone at the mean prices. Every mean reservoir level is therefore at least $R-3$. Removing a different reservoir from the total bound shows $Z_j+1\le B$ for each $j$. All mean levels are now in the original box.

The two averages need not satisfy individual affordability. For each buyer let $s_i=b_i-P_i\cdot Z$. If $s_i>0$, add $\min(s_i,1)$ on a project with full-length slope at least $1/R$. This costs at most the slack, so the preceding demand inequality gives $\min(s_i,1)\le R\delta<1$. Hence $s_i\le R\delta$ for every $i$. The producer gaps $d_j=Z_j(1-\sum_iP_{ij})$ satisfy

$$
0\le\sum_j d_j=\sum_j Z_j-B+\sum_i s_i\le\delta+\sum_i s_i .
$$

Put $\Delta=(1+NR)\delta$. Each $d_j$ is at most $\Delta$. Also $\sum_i s_i\ge-\delta$, while the other $N-1$ slacks are at most $R\delta$ each. Thus every $s_i\ge-\Delta$.

Return $\beta Z$ at prices $P$ in the base market, where $\beta=c/(c+\Delta)$ and $c=10^{-6}\le\min_i b_i$. Each buyer can afford this allocation since $\beta(b_i+\Delta)\le b_i$. Aggregate funding and producer violations are at most $\Delta$. Each $u_i(Z)\le 5(B+\delta)\le10RN$ since every slope is at most 5 and $B\le RN$. By concavity from zero, scaling loses at most $(1-\beta)u_i(Z)$. Regret is therefore at most

$$
\delta+\frac{\Delta}{c}\,10RN
\le \delta+\frac{20R^2N^2\delta}{c}
\le 10^{-40}/N .
$$

The final bound also dominates $\Delta$. The resulting real pair satisfies all four inequalities needed by the base decoder. We use it directly, so we do not require the intermediate pair to satisfy the encoding bounds of the base search problem. Averaging the reported vertex levels and multiplying by $\beta$ preserves their $1/100$ accuracy. Neither operation needs prices.

For fixed $e$ the replication count is polynomial in $N$, with a potentially very large constant. The replicated market has $rN$ buyers, at most $2rN$ projects and at most two segments per component. The full table has polynomial bit length. Sums of polynomially many reported rationals have polynomial bit length by using the product of denominators, and $\beta$ is known from the input. This completes the reduction for fixed **absolute** error. It gives no fixed relative-error lower bound.

## 10. Scope of verification

[SplcMap.lean](../../lean/SplcMap.lean) proves the prefix formula, self-map, Lipschitz and perturbation bounds, and the transfers from zero and small residuals. [SplcBids.lean](../../lean/SplcBids.lean) defines the graph family and proves the budget supporting-line and payment estimates. [SplcReduction.lean](../../lean/SplcReduction.lean) proves the edge inequalities, the robust decoder and the identification with the same market used by the upper bound. [SplcCopies.lean](../../lean/SplcCopies.lean) proves the transfer from replicated solutions to the base problem, including averaging, the affordability repair, the error budget, robust reporting and the fixed $10^{-70}$ specialization. The Lean statements quantify over real market data where appropriate.

The [finite proof](FINITE.md) also covers graph padding and restriction, [support counts](../../lean/SplcSupport.lean), [finite lists of coefficients](../../lean/SplcAlphabet.lean), subdivision of the original schedules, cubical Brouwer, retraction, rounding, a finite certificate and its decoder, the rational verifier, answer sizes, and the two reductions from the neighbor-set game to the accepted-report relation.

The [directed construction](LINE.md) formalizes the request and report strings, handling of malformed inputs, adjacency and signs on nested cube faces, integer color comparisons, polynomial vertex and report length bounds and the recovery of an accepted pair from every End-of-Line answer. [The composition](../../lean/LineAnswer.lean) recovers a threshold-game answer for either accuracy family.

Uniform Boolean circuit generation, polynomial-time bounds, external complexity results and the resulting PPAD classification remain written arguments. The [market](verify.py), [grid](check_grid.py) and [circuit](check_line.py) checks illustrate the constructions.
