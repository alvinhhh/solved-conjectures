# Positive dependence between two exponential spacings

Let $X_a$, $a\in S$, be independent exponential lifetimes of rates $\lambda_a>0$.
Set $n=|S|$, $X_{(0)}=0$ and $D_i=X_{(i)}-X_{(i-1)}$ for their increasing order statistics.

**Theorem.** For $1\le i<j\le n$,
$$
 \operatorname{Cov}(D_i,D_j)\ge0.
$$
Equality holds precisely when $i=1$ or all rates are equal. The same sign and the same equality cases hold for
$$
 \Pr(D_i>x,D_j>y)-\Pr(D_i>x)\Pr(D_j>y)
 \quad (x,y>0).
$$

This answers [Khaledi and Kochar's conjecture, pp. 466 and 472](https://web.pdx.edu/~kochar/Papers/d_papers/PEIS2000.pdf#page=6).
We use the first-failure reduction in [Ireland, Lemma 6](https://github.com/dylanireland/exponential-spacings-covariance/blob/fe7b4cff981513e1f463cc57ae44fa0c4d25e223/paper.tex) and develop the adjacent-pair comparison used in his Theorem 5(b). The key is to compare **two pairs with the same faster clock**. In the covariance expansion, the only negative products for a triple then cancel against positive products from that same triple.

## The race after the first failure

Write $L=L(S)=\sum_{a\in S}\lambda_a$ and $S-a=S\setminus\{a\}$.
The first gap has rate $L$. The first label is $a$ with probability $\lambda_a/L$. Given that label, the residual lifetimes are independent exponentials on $S-a$, independent of the first gap. Indeed, for $t>0$ and $u_b\ge0$ the density in $t$ of a first failure at $a$ with every other lifetime exceeding $t+u_b$ is
$$
 \lambda_a e^{-Lt}\prod_{b\ne a}e^{-\lambda_bu_b}.
$$
Consequently $D_1$ is independent of all later gaps. Every gap has finite second moment, since it is bounded by the sum of the lifetimes.

We use two choices of test function. For ordinary covariance take $f(z)=g(z)=z$.
For the second assertion take $f(z)=\mathbf1_{\{z>x\}}$ and $g(z)=\mathbf1_{\{z>y\}}$.
If $Z$ has exponential rate $v$, put $h_f(v)=\mathbb E f(Z)$.
This is $1/v$ or $e^{-vx}$, respectively. In either case it is strictly decreasing on $(0,\infty)$, as is $h_g$.

Let $d_i^f(S)=\mathbb E f(D_i)$ and $C_{ij}(S)=\operatorname{Cov}(f(D_i),g(D_j))$.
The race description gives
$$
 d_1^f(S)=h_f(L),\qquad
 Ld_{r+1}^f(S)=\sum_{a\in S}\lambda_a d_r^f(S-a).
 \tag{1}
$$
For $1\le r<n$ define $\delta_r^f(a;S)=d_r^f(S-a)-d_{r+1}^f(S)$.
For $1\le r<q<n$, total covariance gives
$$
 L C_{r+1,q+1}(S)=
 \sum_{a\in S}\lambda_a C_{r,q}(S-a)+
 \sum_{a\in S}\lambda_a\delta_r^f(a;S)\delta_q^g(a;S).
 \tag{2}
$$
Thus it remains to control the last sum. The two centered vectors in it need not come with a common ordering.

## An antisymmetric expansion

For $a\ne b$ in $S$ define
$$
 B_1^f(a,b;S)=\frac{h_f(L-\lambda_a)-h_f(L-\lambda_b)}{L},
$$
$$
 B_{r+1}^f(a,b;S)=\frac1L\sum_{c\in S\setminus\{a,b\}}
           \lambda_c B_r^f(a,b;S-c),\qquad r+1<n.
 \tag{3}
$$
Set the diagonal to zero. These matrices are antisymmetric. At every valid rank, $B_r^f(a,b;S)$ has the sign of $\lambda_a-\lambda_b$, including equality. This follows by induction, since the sum in (3) is nonempty at each recursive step.

For $f(z)=z$ the entry is the probability of $a,b$ in that order in positions $r,r+1$ minus the probability of $b,a$, divided by $\lambda_a\lambda_b$. This follows from the first two draws at $r=1$ and conditioning on the first draw thereafter. The recursion also works for the threshold tests.

We claim
$$
 \delta_r^f(a;S)=\sum_{b\in S}\lambda_b B_r^f(a,b;S).
 \tag{4}
$$
At $r=1$ this is (1). For $r+1<n$ we have
$$
\begin{aligned}
 L\delta_{r+1}^f(a;S)
 &= (L-\lambda_a)d_{r+1}^f(S-a)
       -\sum_{c\ne a}\lambda_c d_{r+1}^f(S-c)\\
 &=\sum_{c\ne a}\lambda_c\big[d_r^f(S-a-c)-d_{r+1}^f(S-c)\big]\\
 &=\sum_{c\ne a}\lambda_c\delta_r^f(a;S-c).
\end{aligned}
$$
Insert (4) at rank $r$, interchange the two sums and apply (3).

## Comparing two pairs

For distinct $a,b,c$ of rates $x'\le y'\le z'$ respectively, we prove
$$
 B_r^f(c,a;S)\ge B_r^f(c,b;S).
 \tag{5}
$$

First compare two races which differ only in their slower member of the indicated pair.
Write $G_r(H;u,v)$ for $B_r^f(\text{fast},\text{slow})$ with rates $v\ge u$ and additional clocks $H$ of total rate $U$. By (3),
$$
 G_1(H;u,v)=\frac{h_f(U+u)-h_f(U+v)}{U+u+v},\qquad
 G_{r+1}(H;u,v)=
 \frac{\sum_{d\in H}\lambda_d G_r(H-d;u,v)}{U+u+v}.
$$
For fixed $H,v$ each is nonnegative and nonincreasing in $u\in(0,v]$.
Indeed its numerator is nonnegative and nonincreasing, by induction, and its denominator increases.

Now take $H=S\setminus\{a,b,c\}$.
At $r=1$ the left side of (5) minus the right side is
$[h_f(L-y')-h_f(L-x')]/L\ge0$.
For the step to $r+1$, multiply the difference by $L$ and apply (3).
Every first label in $H$ contributes a nonnegative difference by induction on the smaller race.
The two remaining terms give
$$
 y'G_r(H;x',z')-x'G_r(H;y',z')\ge0
$$
by the preceding comparison. This proves (5) including ties.

## Cancellation on triples

Set $R=B_r^f$ and $Q=B_q^g$, suppressing $S$. Order the labels by increasing rate, breaking ties arbitrarily.
By (4) the last sum in (2) is
$$
 \sum_{a,b,c\in S}\lambda_a\lambda_b\lambda_c R(a,b)Q(a,c).
$$
Terms with $a=b$ or $a=c$ vanish. Terms with $b=c$ give
$$
 \sum_{a<b}\lambda_a\lambda_b(\lambda_a+\lambda_b)R(b,a)Q(b,a).
 \tag{6}
$$
This is nonnegative and is strictly positive when some rates differ.

For each triple $a<b<c$, write $R_{ba}=R(b,a)$ and similarly for the other entries.
After dividing by $\lambda_a\lambda_b\lambda_c$, the six terms for this triple sum to
$$
 \begin{aligned}
 &R_{ba}Q_{ca}+R_{ca}Q_{ba}
  -R_{ba}Q_{cb}-R_{cb}Q_{ba}
  +R_{ca}Q_{cb}+R_{cb}Q_{ca}\\
 &=R_{ba}(Q_{ca}-Q_{cb})+Q_{ba}(R_{ca}-R_{cb})
   +R_{ca}Q_{cb}+R_{cb}Q_{ca}.
 \end{aligned}
$$
Every factor in the last line is nonnegative by (5) and the sign rule.
Thus the last sum in (2) is at least (6).

Starting with $C_{1j}=0$, induction on the population size in (2) proves both inequalities.
For $i>1$, unequal rates give strictness already from (6) at ranks $i-1,j-1$.
If all rates agree, all the matrices vanish in every subpopulation, giving equality throughout. $\square$

The second assertion gives pairwise positive quadrant dependence. It does not imply that the full vector has a totally positive density. Khaledi and Kochar give a counterexample to that stronger property in their Section 3.
