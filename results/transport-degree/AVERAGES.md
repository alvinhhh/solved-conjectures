# Sharp average degrees in uniform optimal transport

[Source degree](README.md) · [Uniform theorem in Lean](../../lean/AverageUniform.lean) · [Exact arithmetic checks](verify-averages.py)

## The question and the answer

[Johnson and Steinerberger, *Rigidity of Kantorovich Solutions in Discrete Optimal Transport*, v2, §2.2, pp. 4–5](https://arxiv.org/pdf/2311.18764v2#page=4) ask how sharp their upper bounds are. Their inequalities (2) and (3) concern the mean numbers of targets reached per source and sources used per target. They have the same numerator, the number $E$ of positive entries. Their common upper bound is

$$
E-n\le m\sqrt n.
$$

Here is the deterministic worst case, uniformly in the number of targets. The source paper does not propose the formula below.

Let $1\le m\le n$ be integers. A plan $P$ is a nonnegative real $m\times n$ matrix with row sums $1/m$ and column sums $1/n$. It is optimal for a real cost matrix $C$ if it minimizes $\sum_{i,j} C_{ij}P_{ij}$ among such plans. Impose just the condition

$$
C_{ik}+C_{j\ell}\ne C_{i\ell}+C_{jk}
\qquad(i\ne j,\ k\ne\ell).
$$

This reads the last term printed as $c(y_j,x_k)$ in §2.2 as $c(x_j,y_k)$, following the four-corner argument in [§3.1](https://arxiv.org/pdf/2311.18764v2#page=5). In §3.2 the target degrees run through $j=1,\ldots,n$, and the final source sum runs through $i=1,\ldots,m$. These index corrections give $E$ on both sides of that double count.

Write $D(m,n)=\max(E-n)$, ranging over **all** these costs and **all** their optimal plans. Define

$$
S=m(m-1),\qquad \tau=\frac Sn,\qquad
U(m,n)=\min_{h\in\mathbb Z,\ h\ge1}
\left(\frac{(h-1)n}{2}+\frac{S}{2h}\right).
$$

**Theorem.** The greatest pair of mean degrees, attained simultaneously, is

$$
\left(\frac nm+\frac{D(m,n)}m,\ 1+\frac{D(m,n)}n\right).
$$

For every size, $0\le D\le U\le\sqrt{nS}\le m\sqrt n$. For every $\varepsilon>0$ there is an $M$ such that **for every** $M\le m\le n$,

$$
\boxed{\left|\frac{D(m,n)}{U(m,n)}-1\right|<\varepsilon.}
$$

In particular, the excesses over $n/m$ and $1$ are asymptotic to $U/m$ and $U/n$ with the same uniform relative error. The following values are exact.

$$
D(1,n)=0,\qquad D(2,n)=n\bmod 2,\qquad
D(m,n)=U(m,n)=\binom m2\quad(m\ge3,\ n\ge\binom m2).
$$

For $m\to\infty$ and $n=o(m^2)$, we have $D\sim m\sqrt n$. Thus the leading constant in both original upper bounds is one in this range. More precisely, given $\varepsilon>0$ there are $\delta>0$ and $M$ such that $M\le m\le n\le\delta m^2$ implies $|D/(m\sqrt n)-1|<\varepsilon$.

The theorem permits longer alternating cycles of tied costs. The [three-by-three example](PROOF.md#why-ties-matter) illustrates why the existence of a sparse optimum, as recalled in the paper's v2 note, leaves room for a larger support on the same optimal face. No assertion about typical costs, a specified geometry, or unique optimizers is intended. Outside the exact cases above we give an asymptotic result, with no claim of a general finite formula.

## Relation to the Zarankiewicz problem

A binary matrix with no rectangle of four ones has at most $Z_{2,2}(m,n)$ ones. In that problem $n+U$ is exactly the minimum of **S. Roman's** bounds $A_1^h$ (*A problem of Zarankiewicz*, 1975). The binary equality $Z_{2,2}=n+\binom m2$ for $n\ge\binom m2$ is due to [K. Čulík (1956)](https://doi.org/10.4064/ap-3-1-165-168). See [Chen, Horsley and Mammoliti, *Exact values for some unbalanced Zarankiewicz numbers*, §1](https://arxiv.org/html/2202.05507v2) for both attributions, sharper finite bounds, many exact results and the unweighted transition asymptotic in Corollary 1.4. Their [*Zarankiewicz numbers near the triple system threshold*, Theorems 1.1–1.2](https://arxiv.org/html/2310.12685v2) gives further exact values, including the whole binary interval $\binom m2/3\le n\le\binom m2$.

Here every proposed incidence must carry **strictly positive mass** with prescribed margins. Already for $(m,n)=(2,4)$ the binary maximum is five and the transport maximum is four. Conversely, classical designs can give equality directly. In a $2$-$(m,k,1)$ design with $n$ blocks, each point is in $(m-1)/(k-1)$ blocks. Putting $1/k$ on each incidence gives row sum $n/m$ and column sum one, and $\tau=k(k-1)$ gives $D=U=n(k-1)$ in our size range. See [Damásdi, Héger and Szőnyi, §3](https://real.mtak.hu/13977/1/DHSzFIN.pdf#page=12) for Reiman's bound and design equality cases, and [Idel, Theorem 4.1](https://arxiv.org/html/1609.06349#S4) for the general prescribed-margin support criterion.

The argument below uses classical pair counting, affine geometry and clique packings. Its purpose is to achieve the bounds with positive masses for arbitrary sizes, including nonintegral $n/m$. We make no claim of priority for this realization.

## Proof

### 1. Feasible supports and the upper bound

Multiply a plan by $n$ and put $d=n/m$. From here on rows have supply $d$ and columns have demand one. This scaling preserves supports and optimality.

An optimal plan has no positive rectangle. If one existed, add a sufficiently small amount along one diagonal and subtract it along the other. Both signs preserve nonnegativity and margins, and the two changes in cost are nonzero and opposite. Conversely, given a feasible plan with no positive rectangle, set the costs to zero on its support and to distinct nonnegative integer powers of four elsewhere. Every rectangle contains a nonzero cost, and its largest cost exceeds the sum of the other three. This gives the required inequality. The plan has cost zero, the minimum since all costs are nonnegative.

Such a plan always exists. Partition an interval of length $n$ successively into $m$ intervals of length $d$, and independently into $n$ unit intervals. Use the lengths of intersections. Two disjoint row intervals can both meet with positive length at most one column interval, since it would have to straddle a boundary between the rows. The set of attainable sizes is therefore nonempty and finite. Every column has positive demand, so the maximum is at least $n$. Both degree sums are $E$, proving the assertion about their simultaneous maxima.

For column degrees $k_j$, a pair of rows occurs in at most one column. Thus $\sum_j k_j(k_j-1)\le S$. For every positive integer $h$, the product $(k_j-h)(k_j-h-1)$ is nonnegative. Rearranging and summing gives

$$
2h(E-n)\le S+h(h-1)n.
$$

Write $F_h$ for the expression minimized in $U$. Since $F_{h+1}-F_h=n/2-S/(2h(h+1))$, the minimizers are precisely the positive integers satisfying

$$
h(h-1)\le\tau\le h(h+1).
$$

This proves $D\le U$. To bound the envelope itself, take $h=\lceil\sqrt\tau\rceil$ if $S>0$. Both $h-1$ and $\tau/h$ are at most $\sqrt\tau$, so $U\le n\sqrt\tau=\sqrt{nS}$. For $S=0$ use $h=1$. For $m\ge2$, the minimizing expression is strictly positive.

### 2. Exact values with pair columns

Take $m\ge3$ and $n\ge B=\binom m2$. Use one column for each unordered row pair and $n-B$ singleton columns, each of mass one. Distribute the singletons as evenly as possible. Their row counts $p_i$ sum to $n-B$ and differ by at most one. In column $\{i,j\}$ give row $i$ the amount

$$
\frac12+\frac{p_j-p_i}{m}
$$

and row $j$ the complement. Both shares are at least $1/2-1/m>0$. The sum in row $i$ is

$$
p_i+\frac{m-1}{2}+\frac{n-B-mp_i}{m}=\frac nm.
$$

No pair repeats. There is one unit of excess per pair, matching $F_1=B$.

For $m=1$ every column is private. For $m=2$ at most one column is shared. Its share in the first row would have to be $n/2$ minus an integer, strictly between zero and one. For even $n$ this is impossible. For odd $n$ split one column equally and give each row $(n-1)/2$ private columns.

### 3. Completing a partial plan

Suppose $a\le m$ rows already fill $b$ columns of unit demand with no positive rectangle and no row load greater than $d$. Let $e_i$ be the remaining supply of each of these rows. It suffices for completion that

$$
\#\{i:e_i>0\}\le(m-a)d.
$$

Indeed $n-b=(m-a)d+\sum_i e_i$. Give each of the $a$ rows $\lfloor e_i\rfloor$ private full columns, and reserve one further distinct column for each underfilled row, placing the fractional part there. These use at most $n-b$ columns by the displayed condition. A zero fractional part leaves the reserved column empty.

Fill all remaining demands using the other $m-a$ rows by intersecting consecutive supply and demand intervals, as in step 1. Their total lengths agree. Two new rows share at most one column. An old row meets the new rows only in its one possible fractional column, and no pair of old rows has gained a common column. Every new column contributes at least one positive entry. Hence if the original $b$ columns had $E_0$ positive entries, then $D\ge E_0-b$.

### 4. Large $\tau$ via affine planes

Fix $0<\varepsilon<1$, put $\eta=\varepsilon/16$, and take an integer $T\ge\eta^{-2}$. For $\tau\ge T$ let $r=\sqrt n$. Then $d/r=r/m\le\eta$. For sufficiently large $m$, uniformly in $n\ge m$, there is a prime

$$
(1-2\eta)r\le q\le(1-\eta)r.
$$

Indeed the prime number theorem gives a prime in $[(1-\eta)x,x]$ for every sufficiently large $x$, by subtracting the estimates for the sums of $\log p$ up to the two endpoints. Apply this to $x=(1-\eta)r$ and use $(1-\eta)^2\ge1-2\eta$. We have $q>d$ and

$$
q^2+2qd\le ((1-\eta)^2+2(1-\eta)\eta)n\le n.
$$

Use the $q^2$ points of $\mathbb F_q^2$ as columns. Let $s=\lceil q/d\rceil$, so $2\le s\le q$ since $d\ge1$. Use all lines of $s$ distinct finite slopes as $a=sq$ rows. Parallel lines are disjoint and lines of different slopes meet once. Each point lies on one line of each slope. Give each incidence of the first $s-1$ slopes mass $d/q$, and each incidence of the last slope mass $1-(s-1)d/q$. The last weight belongs to $(0,d/q]$. This fills every point column, gives load $d$ on the first slopes and leaves at most $q$ underfilled rows. Moreover

$$
(m-a)d\ge n-q^2-qd\ge qd\ge q.
$$

This also proves $a\le m$. By completion,

$$
D\ge(s-1)q^2\ge q^3/d-q^2.
$$

Since $r^2=md$, dividing by $mr$ gives

$$
\frac{D}{mr}\ge(q/r)^3-(q/r)^2\,d/r
\ge (1-2\eta)^3-\eta\ge1-7\eta.
$$

Thus $D\ge(1-\varepsilon)U$ throughout this range for sufficiently large $m$.

### 5. Packing small cliques

For a fixed integer $k\ge2$ and any $\delta>0$, every sufficiently large set of $L$ vertices admits a family $\mathcal P_k$ of $k$-subsets with no repeated pair and

$$
|\mathcal P_k|k(k-1)\ge (1-\delta)L(L-1).
$$

A vertex occurs in at most $(L-1)/(k-1)$ blocks, since each occurrence uses $k-1$ different neighbors. We give the elementary packing argument to make the available sizes explicit.

With $L\ge k$, choose the largest $t\equiv1\pmod{k!}$ with $kt\le L$. This leaves fewer than $k\cdot k!$ vertices outside $k$ groups of size $t$. Label the groups $i=0,\ldots,k-1$ and their vertices by $\mathbb Z/t\mathbb Z$. For every $x,y$ in this ring take the block

$$
\{(i,x+iy):0\le i<k\}.
$$

Every pair from different groups occurs once. Indeed two prescribed coordinates in different groups determine $y$ uniquely by subtraction, since their nonzero index difference is coprime to $t$. Then they determine $x$. For $t=1$ there is just one block. Recurse inside each group. No internal pair was used across groups.

For clarity, stop after $b$ levels or when the current set has fewer than $k$ vertices. At each level the discarded vertices cost at most $2k\cdot k!\,L$ ordered pairs in total, counting a set smaller than $k$ as discarded. The remaining sets at depth $b$ have total size at most $L$ and individual size at most $L/k^b$. Counting diagonals too, this gives

$$
L^2-|\mathcal P_k|k(k-1)
\le k^{-b}L^2+2bk\cdot k!\,L.
$$

Choose $b$ first with $k^{-b}<\delta/2$, then $L$ large enough to make the linear term at most $\delta L^2/2$. This proves the claim for $0<\delta<1$, which suffices.

### 6. The transition range $2\le\tau\le T$

Now fix the integer $T$ from step 4. Choose a minimizing $h\ge2$, using $h=2$ at $\tau=2$. Then $h\le T$. For $0\le z\le1$ put

$$
f(z)=\frac{z}{h(h-1)}+\frac{1-z}{h(h+1)},\qquad
g(z)=\frac zh+\frac{1-z}{h+1}.
$$

By the minimizer inequalities there is $\lambda\in[0,1]$ with $f(\lambda)=1/\tau=n/S$. The identity $g(z)=(h-1)f(z)/2+1/(2h)$ gives $U=Sg(\lambda)$.

Set $\delta=\varepsilon/5$. Choose **one fixed** $L$ with $1/L\le\delta$ large enough for step 5 with error $\delta$ for every $2\le k\le T+1$. For $m$ large take the largest positive $q\equiv1\pmod{L!}$ with $Lq+2T\le m$. Then

$$
2T\le m-Lq<2T+L\cdot L!.
$$

Thus $Lq\ge(1-\delta)m$ and $1/q\le\delta$ for all sufficiently large $m$ independently of $n$. This $q$ need not be prime.

Arrange $a=Lq$ rows in $L$ groups of size $q$. Use the $q^2$ transversal blocks $\{(i,x+iy):0\le i<L\}$ from step 5, now modulo $q$. For fixed $y$, varying $x$ partitions the rows. Select $t=\lfloor\lambda q\rfloor$ values of $y$. Inside every transversal with one of these values place a copy of $\mathcal P_h$ on the $L$ group labels. Use $\mathcal P_{h+1}$ for all other values. Each small block of size $k$ gives one column with mass $1/k$ on each of its rows. Distinct transversals share no pair and neither does a packing inside a transversal.

Put $\lambda'=t/q$. The choice of **whole** classes indexed by $y$ controls the load of every row, even for irregular packings. Each row occurs in one transversal for each $y$, so step 5 bounds its load by

$$
(L-1)q f(\lambda')\le (L-1)q f(\lambda)
\le \frac{m-1}{\tau}=d.
$$

The first inequality uses rounding down and the fact that $f$ is increasing. Further, $(m-a)d\ge2T(m-1)/T\ge m$ for $m\ge2$. Completion applies.

One copy of $\mathcal P_k$ contributes at least $(1-\delta)L(L-1)/k$ to the excess, since each block contributes $k-1$. Consequently

$$
D\ge (1-\delta)q^2 L(L-1)g(\lambda').
$$

The rounding loss is small uniformly, even near a change of minimizing line. In fact $0\le g(\lambda)-g(\lambda')\le1/(qh(h+1))$ and $g(\lambda)\ge1/(h+1)$. Hence

$$
\frac DU\ge
(1-\delta)\left(\frac{Lq}{m}\right)^2
\left(1-\frac1L\right)\frac{m}{m-1}
\left(1-\frac1{qh}\right)
\ge(1-\delta)^5\ge1-\varepsilon.
$$

### 7. Uniformity and consequences

Given $0<\varepsilon<1$, step 4 chooses $T$ and a threshold for $m$. For this fixed $T$, step 6 chooses $L$ and then a second threshold. Take the maximum of the thresholds and $3$. For every $n\ge m$ the remaining range $\tau\le2$ has $D=U$ by step 2. This proves the uniform lower estimate. Using a smaller positive error and $D\le U$ gives the strict ratio statement for any $\varepsilon>0$.

For the leading constant, the arithmetic–geometric mean inequality gives $F_h+n/2\ge\sqrt{nS}$ for every $h$. Hence

$$
1-\frac1m-\frac{\sqrt n}{2m}
\le\frac{U}{m\sqrt n}\le1.
$$

Together with uniformity this gives the stated estimate when $n/m^2$ is small, and the limit when it tends to zero.

**An asymptotic piecewise formula.** If $m\to\infty$ and $n/m^2\to c>0$, then

$$
\frac{D}{m^2}\longrightarrow
\min_{h\ge1,\ h\in\mathbb Z}\left(\frac{(h-1)c}{2}+\frac1{2h}\right).
$$

Indeed $\tau\to1/c$ keeps all minimizers in a fixed finite set, so one may take limits in that finite minimum. Either adjacent line gives the same value at a tie. This consequence is derived here from the uniform theorem. It is not a separate Lean limit statement.

## Verification

[AverageModel](../../lean/AverageModel.lean) defines the attainable support sizes using the original probability margins. Its `supports_iff` converts to rectangle-free matrices in column units, and `exact_D` proves attainment. [AverageUpper](../../lean/AverageUpper.lean) proves the minimizing-line bounds. [AverageExact](../../lean/AverageExact.lean) gives the exact cases and `exact_means`. For two rows and even $n$, Lean uses the equivalent upper bound obtained by summing the individual row bounds.

[AverageCompletion](../../lean/AverageCompletion.lean) proves the completion estimate. [AveragePlane](../../lean/AveragePlane.lean) and [AverageDense](../../lean/AverageDense.lean) give the affine construction and its uniform estimate. [TransportPrimes](../../lean/TransportPrimes.lean) derives the prime interval from `WeakPNT` using the selected [PrimeNumberTheoremAnd sources by Alex Kontorovich and contributors](https://github.com/AlexKontorovich/PrimeNumberTheoremAnd/tree/127b50e33f6033e2147921167a117af96d9ba4ea). [AverageDesign](../../lean/AverageDesign.lean), [AverageTransition](../../lean/AverageTransition.lean) and [AverageBounded](../../lean/AverageBounded.lean) prove the packing, load and transition estimates.

The six conclusions in [AverageUniform](../../lean/AverageUniform.lean) are `uniform_lower`, `uniform_ratio`, `mean_ratios`, `leading`, `ratio_tendsto` and `leading_tendsto` in namespace `Transport.Average`. The last two apply along any filter with $m$ tending to infinity and $m\le n$ eventually, with the additional hypothesis $n/m^2\to0$ for the leading constant.

After installing the [pinned dependencies](../../lean/README.md), run from the repository root

```sh
(cd lean && lake env python3 -B check.py AverageUniform)
python3 -B results/transport-degree/verify-averages.py
```

The Python check uses exact rational masses. It verifies 630 pair and small-row plans, seven affine plans, 45 recursive packings and 16 transition plans, including sizes on both sides of $\tau=6$. Each complete plan is checked for its margins, positivity at every listed incidence, absence of repeated row pairs and the claimed finite support bounds. Small plans also receive explicit costs and a check of all alternating rectangle sums. The limits follow from the estimates in the proof.
