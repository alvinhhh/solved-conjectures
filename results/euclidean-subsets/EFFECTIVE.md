# Computing a sufficient threshold for the eventual values

For each fixed $n\ge3$, a sufficient threshold for [the value formula (1)](PROOF.md) is computable. We give a terminating procedure without a complexity bound or a numerical evaluation. All section references below are to [the general proof](PROOF.md).

## Parameters and quantifiers

Use $p=n+1$, $r=\lfloor p/2\rfloor$ and $Q=\{r,p-r\}$. In **both** tests a simplex $U$ means exactly $p$ columns $u_i\in\mathbb R^{p-1}$ satisfying

$$
U^{\mathsf T}U=\frac{p\,\mathrm{Id}-\mathbf1\mathbf1^{\mathsf T}}{p-1}.
$$

All vector variables other than coefficient lists lie in $\mathbb R^{p-1}$.

For each $h\in\{0,\ldots,p-1\}$, fix $j_q=(h-q)\bmod p$ in $\{0,\ldots,p-1\}$ for each $q\in Q$. For real $k$ put

$$
a_q=(k-q-j_q)/p,\qquad c_q=k-2a_q-1,\qquad
B_k=\max_{q\in Q}\left(1+\frac{L-1}{1+R(p,j_q)/[c_q(c_q-2)]}\right).
$$

Only the conclusion for integers $k\equiv h\pmod p$ will be needed. On every branch $B_k\to L$.

Enumerate pairs of a rational $0<\varepsilon<1/4$ and an integer $K\ge p+1$ by increasing sum of numerator, denominator and $K$. For each pair require, for every branch and all real $k\ge K$, first $c_q>2$ for every $q$, then $B_k>0$ and the two tests below. The index sets have size bounded in terms of $p$ alone. Norms and finite extrema are semialgebraic, and we check positivity of denominators before clearing them. Hence each candidate is decidable by first-order decision over the real closed field of real numbers.

## Test 1. Localization

For all integers $2\le a\le p$ and $1\le q_0<a$, let $J=\{1,\ldots,a\}$. Quantify over all unit-ball vectors $v_i$ and all $\lambda_i\in[0,1]$ with $\sum_i\lambda_i=q_0$ satisfying

$$
\left\|\sum_i(y_i-\lambda_i)v_i\right\|^2\ge B_k
\quad\text{for every binary }y\text{ of sum }q_0.
$$

No realization by a larger family is required. Put $s=-\sum_i\lambda_i v_i$. Require $a=p$, $q_0\in Q$, $\|s\|\le\varepsilon$, and the existence of a simplex $U$ with $\|v_i-u_i\|\le\varepsilon$ for all $i$ and the following two properties.

* Every unit-ball vector $w$ with $\|s-w+\sum_{i\in J\setminus E}v_i\|^2\ge B_k$ for all $E\subset J$ of size $p-q_0-1$ is within $\varepsilon$ of some $u_i$, allowing also distance at most $\varepsilon$ to zero if $p=2r+1$ and $q_0=r$.
* In that exceptional case, for every $w,w'$ of norm at most $\varepsilon$, at least one $(r+2)$-set $Y\subset J$ satisfies $\|s-w-w'+\sum_{i\in Y}v_i\|^2<B_k$.

For every sufficiently small fixed $\varepsilon$ this holds for $K$ sufficiently large. Indeed along a contrary sequence as $k\to\infty$, use a limiting simplex from §2 as the witness. The first additional condition then follows by compactness as in §2. The strict inequality $\sqrt{R(p,r+2)}+2\varepsilon<\sqrt L$ suffices for the second condition.

## Test 2. Local comparison

Take each $q\in Q$ and all real $b_i\ge0$ with $\sum b_i=k-q$. Take a simplex $U$, unit-ball columns $v_i,W_i$ within $\varepsilon$ of $u_i$, and $s'$ with $\|s'\|\le2\varepsilon$. Assume

$$
\|U(b/k)\|\le\varepsilon+2\varepsilon/k,\qquad
W b=s'+\sum_i(v_i-W_i).
$$

Require $d_i=k-2b_i-1>0$ for all $i$. Only then define $G,\theta,x,P,z$ as in §§1–3. For every label $i$ and every vector $e$ of norm $\rho\le 2\varepsilon$ with $\|W_i+e\|\le1$, put $\delta=\max(\|P\|_{\mathrm F},\|z\|,\rho)$. For binary $y$ of sum $q$ define

$$
D_y=f^{\mathsf T}P f+2\langle W f,z\rangle,\qquad f=y-x.
$$

Require that the following inequalities imply $\delta=0$.

$$
D_y+(p+1)^2\delta^2\ge0\quad(\text{all }y),\qquad
D_y-2\langle W f,e\rangle+(p+1)^2\delta^2\ge0\quad(y_i=0).
$$

This test passes simultaneously for all small enough $\varepsilon$ and large enough $K$. Otherwise along $\varepsilon\to0$ and $k\to\infty$, take a convergent subsequence of the simplices. Then $b_i/k\to1/p$ by the first assumed bound and $\sum_i b_i/k\to1$, so $d_i>0$ eventually. As in §2, $x_i\to q/p$ and $G-W^{\mathsf T}W\to0$ after fixing $q$ along a subsequence. Also $z=W b+Wx\to0$ by the second assumed identity. Hence $\delta\to0$. If $\delta>0$, fix the label $i$ along a further subsequence and divide by $\delta$. As in §3 the first inequalities force $P/\delta\to0$ and $z/\delta\to0$ along the subsequence, so $\|e\|/\delta\to1$. The second inequalities and $\|W_i+e\|\le1$ rule out such a limit by the last spanning argument of §3. The argument uses no integrality of the $b_i$.

We may therefore fix a sufficiently small rational $\varepsilon$ for both tests, then increase $K$ to work for all finitely many branches. The enumeration terminates.

## Sufficiency for integer cardinalities

Given an actual family with $M_k(F)\ge B_k$, the affine reduction has at least two fractional entries because $B_k>0$. Test 1 permits the grouping in §2, dropping the possible single member near zero. Let $q=q_0+1$ if one member is dropped and $q=q_0$ otherwise. Take $s'$ to be the sum over the remaining $I$, so $\|s'\|\le2\varepsilon$. The group radii give $\|W_i-u_i\|\le\varepsilon$ and $\|Ub-s'\|\le(k-q)\varepsilon$. Counting the one extra member $v_i$ in each group gives the identity for $Wb$ in Test 2. Take $e$ to be a residual of largest norm over all groups and $i$ its group. Then $\|e\|\le2\varepsilon$. Since the actual $b_i$ are integers with $d_i>0$, §1 gives $B(b,q)\le B_k$, so (5) of §3 holds. Both sets of inequalities follow by the two omission averages of §3 and the bound $\|z-E\|\le(p+1)\delta$. Thus $P=0$ and all groups are constant. A binary selection now has squared norm $B(b,q)\le B_k$. Conversely, $K\ge p+1$ and $c_q>2$ ensure that each balanced construction in §1 is feasible. Consequently a successful pair gives a valid threshold for (1).

The threshold certified here concerns only (1). The classification of all maximizers may require a larger threshold. For $n=3$ a [separate argument](THREE.md) gives the values for every $k$.
