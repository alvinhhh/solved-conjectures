# A counterexample to the span-dependent Penrose–Banzhaf estimate

[Question and sources](README.md) · [Lean conclusion](../../lean/KurzBound.lean) · [Exact checks](verify.py)

## The question

For positive weights $w_i$ with $\sum_i w_i=1$, a coalition wins if its weight is at least $1/2$. Write $\Delta=\max_i w_i$ and $\Lambda=\max_i w_i/\min_i w_i$. A swing for $i$ is a losing coalition omitting $i$ that wins upon adding $i$. Divide each voter's number of swings by the total number of swings to get the normalized Penrose–Banzhaf vector $\beta$.

[Kurz, Conjecture 1](https://arxiv.org/pdf/1808.03197#page=4) proposes that a single constant $C>0$ satisfies

$$
\sum_i|\beta_i-w_i|\le C\Delta\Lambda
$$

for every such game. The intended constant is independent of the number of voters. In a fixed dimension $n$, even $2n$ works by the trivial bounds $\Vert\beta-w\Vert_1\le 2$ and $\Delta\Lambda\ge 1/n$.

**Theorem.** The ratio $\Vert\beta-w\Vert_1/(\Delta\Lambda)$ is unbounded, even along games with $\Lambda\to1$.

## Two almost equal weights

Let $k\ge1$ and $m=2k+1$. Give $m$ high voters integer weight $2m+1$ each and $m$ low voters integer weight $2m-1$ each. The total is $4m^2$. Use quota $2m^2$, or divide everything by $4m^2$ to obtain normalized weights and quota $1/2$.

Every set of at most $m-1$ voters loses since $(m-1)(2m+1)<2m^2$. Every set of at least $m+1$ voters wins since $(m+1)(2m-1)>2m^2$. An $m$-set with $h$ high voters weighs $2m^2+2h-m$. It wins exactly when $h\ge k+1$. The odd size leaves no tie.

View a swing as an edge joining two coalitions. Each swing touches exactly one $m$-set. A winning $m$-set gives $m$ swings by deletion and a losing one gives $m$ swings by insertion. Thus the total is

$$
D=m\binom{2m}{m}.
$$

## Exchanging two voters

Fix one high voter $u$ and one low voter $v$. Let $b_u,b_v$ count their swings. Fix a set $S$ of the remaining $2m-2$ voters and write $f$ for the winning indicator. Use $Su$ as shorthand for $S\cup\{u\}$. The contribution to $b_u-b_v$ from the four corners $S,Su,Sv,Suv$ equals

$$
[f(Su)-f(S)]+[f(Suv)-f(Sv)]-
[f(Sv)-f(S)]-[f(Suv)-f(Su)]
=2[f(Su)-f(Sv)].
$$

As $S$ varies, each swing of either voter occurs exactly once. The bracket on the right equals one just when $Su$ wins and $Sv$ loses. This requires $|S|=m-1$ and exactly $k$ voters of each type in $S$. There are $2k$ available voters of each type. Consequently

$$
b_u-b_v=2\binom{2k}{k}^{\!2}.
$$

Pair the voters into $m$ high–low pairs. In each pair the sum of the absolute errors is at least the signed error of the high voter minus that of the low voter. Summation gives

$$
\Vert\beta-w\Vert_1\ \ge\
\frac{2\binom{2k}{k}^2}{\binom{2m}{m}}-\frac{1}{2m}.
\tag{1}
$$

In fact the distance is the absolute value of the right side. Within each class all errors are equal, and the two classes have equal size and opposite total error. The lower bound alone suffices.

## Growth of the error

Set $a_j=4^{-j}\binom{2j}{j}$. For $j\ge1$,

$$
\frac{1}{4j}\le a_j^2\le\frac{1}{j+1}.
$$

Indeed $a_1=1/2$, and cancellation of factorials gives
$a_{j+1}/a_j=(2j+1)/(2j+2)$. Squaring and clearing denominators yields

$$
\frac{j}{j+1}\le
\left(\frac{2j+1}{2j+2}\right)^2\le
\frac{j+1}{j+2}.
$$

Multiplying the inductive bounds for $a_j^2$ by the respective end terms proves both inequalities at $j+1$.

Since $m=2k+1$, the binomial term in (1) equals $a_k^2/(2a_m)$. It follows that

$$
m\Vert\beta-w\Vert_1
\ge \frac{m\sqrt{m+1}}{8k}-\frac12
> \frac{\sqrt{m+1}}4-\frac12 .
$$

On the other hand,

$$
m\Delta=\frac{2m+1}{4m}\le 1,\qquad
\Lambda=\frac{2m+1}{2m-1}\le3.
$$

For any proposed $C$, choose $k>(12C+2)^2$. Then $m\Vert\beta-w\Vert_1>3C\ge mC\Delta\Lambda$. This also allows an arbitrarily large lower cutoff on $k$. The displayed span tends to one. $\square$

## Relation to the Shapley–Shubik index

A swing with $s$ predecessors contributes $s!(2m-1-s)!/(2m)!$ to its voter's pivot probability in a uniform labelled order. Here $s$ is either $m-1$ or $m$, so the contribution is $1/D$ in both cases. The two normalized power vectors therefore coincide on the entire family. This also explains the [formal computation of the denominator](../../lean/KurzTotal.lean) by summing pivot probabilities.

[Kurz, Corollary 5.7](https://arxiv.org/pdf/1808.03165v3#page=15) already rules out the unrestricted linear Shapley–Shubik estimate using a family with growing span. The result above concerns the **span-dependent Penrose–Banzhaf estimate**, for which the near equality of the weights is crucial.
