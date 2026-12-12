# The lower median can violate exponential accuracy

[Question and sources](README.md) · [Lean theorem](../../lean/FosAnswer.lean)

## The counterexample

In the [November 19, 2016 manuscript by Filmus, Oren and Soundararajan, Conjecture 5.3](https://www.cs.toronto.edu/~yuvalf/WVG.pdf#page=10), take $p=1/2$ and even $n\ge2$. Let $Y_i$ be independent uniforms on $[0,1]$. Use raw weights
$$
X_i=1+\eta Y_i,\quad \eta=1/1024,
$$
and normalize by the observed sum. The common raw law is uniform on $[1,1+\eta]$ and meets the density conditions in Definition 3.1. The law is absolutely continuous, nonconstant and positive. Its density is $1024$ on the interval and zero elsewhere, so it is bounded by $4096\cdot 2^{-u}$ at every real $u$. The lower endpoint is one, so the extra condition for a zero lower endpoint does not apply.

Write $z=Y_{(n/2)}$ for the lower sample median, $y=\sum_i Y_i/n$ and
$$
x=1+\eta z,\quad A=1+\eta y,\quad \mu=1+\eta/2,\quad m=(x+\mu)/2.
$$
The sample has no ties almost surely. Dividing by the positive sum preserves its order, so the voter's normalized weight is $w=x/(nA)$. The two conditional means of a raw draw below and above $x$ are $(1+x)/2$ and $(x+1+\eta)/2$. Both conditioning events have positive probability almost surely. Their equally weighted average is $m$. The mixture uses the prescribed $p=1/2$, even though only $n/2-1$ of the other $n-1$ labels lie below the median. The main term in the conjecture is therefore $B_n=\mathbb E[x/(nm)]$. Denote the expected pivot probability of this voter at quota $q$ by $P_n(q)$. The order of the labelled voters is uniform and independent of the weights. A voter is pivotal when the preceding total is below the quota and adding that voter makes the total at least the quota.

We prove that in every nonempty open subinterval of $(0,1)$ some **fixed** quota $q$ fails
$$
n^2(P_n(q)-B_n)\longrightarrow 0
$$
along the even integers. Indeed a bound $|P_n(q)-B_n|\le C\rho^n$ with $C\ge0$ and $0<\rho<1$ would imply this convergence, even with constants depending on $q$. Taking the interval $(1/4,3/4)$ fixes the margin from the endpoints at $1/4$ throughout. This disproves the last sentence of Conjecture 5.3. The argument is compatible with the weaker $o(1/n)$ estimate displayed in [the earlier arXiv version, §8.2, Conjecture 3](https://arxiv.org/pdf/1601.06223#page=18).

## 1. Testing a pivot against a smooth quota density

Fix a nonnegative smooth function $h$ of integral one supported in a compact subinterval of $(0,1)$. In an arbitrary deterministic electorate with nonnegative normalized weights $w_i\le2/n$, write $w$ for the designated voter's weight, $Q=\sum_i w_i^2$, and $\phi(q)$ for this voter's probability of being pivotal in a uniform order. Then
$$
\int_0^1 h(q)\phi(q)\,dq
=w+w^2-wQ+O_h(n^{-5/2}).
\tag{1}
$$
The error is uniform in the electorate and in the designated label.

To see this, give every voter an independent uniform arrival time. Conditional on the designated time $t$, the preceding total $S$ is a sum of the other weights independently included with probability $t$. Equivalently, a particular set of $j$ other labels gets coefficient $\int_0^1t^j(1-t)^{n-1-j}\,dt=j!(n-1-j)!/n!$, its permutation probability. For a set of total weight $S$ the pivot interval is $(S,S+w]$, so the weighted integral is $\int_S^{S+w} h(q)\,dq$.

Put $Z=S-t(1-w)$. Conditional on $t$ we have
$$
\mathbb E Z=0,\qquad
\mathbb E Z^2=t(1-t)(Q-w^2),\qquad
\mathbb E Z^4\le3Q^2 .
$$
In the last expansion a term with a singleton factor vanishes. The remaining terms are bounded by $\sum_j w_j^4+6\sum_{j<k}w_j^2 w_k^2$. As $Q\le 2/n$, Cauchy–Schwarz gives $\mathbb E|Z|^3=O(n^{-3/2})$.

The integral over $[S,S+w]$ is $w h(S+w/2)+O_h(w^3)$ by Taylor expansion about the midpoint. Now expand $h(S+w/2)$ about $t$. The displacement is $Z+(1/2-t)w$, whose third absolute moment is $O(n^{-3/2})$ uniformly. Its second moment differs from $t(1-t)Q$ by at most $2w^2$. Thus, conditional on $t$, the expected integral is
$$
w h(t)+w^2(1/2-t)h'(t)+w Q\,t(1-t)h''(t)/2+O_h(n^{-5/2}).
$$
Integrating in $t$ gives (1). Integration by parts gives $\int_0^1(1/2-t)h'(t)\,dt=1$ and $\int_0^1 t(1-t)h''(t)/2\,dt=-1$ because $h$ vanishes near the endpoints.

## 2. A signed bias from the lower median

The raw weights are in $[1,2]$, so (1) applies to their normalization. Since $Q\ge1/n$, it suffices to upper bound
$$
D=n^2\left(w+w^2-\frac wn-\frac{x}{nm}\right)
=n(m-A)\frac{x}{Am}+(x-A)\frac{x}{A^2}.
$$

Write $z'=z-1/2$ and $y'=y-1/2$. For $B=m$ or $A$, all denominators are at least one, and the identity
$$
\frac{x}{AB}-\frac1\mu=\frac{x-A}{AB}+\frac{\mu-B}{B\mu}
$$
bounds its absolute value by $2\eta(|z'|+|y'|)$. Also $|m-A|$ and $|x-A|$ are at most $\eta(|z'|+|y'|)$. Hence
$$
D\le\frac{n(m-A)+(x-A)}{\mu}
   +6(n+1)\eta^2\left((z')^2+(y')^2\right).
\tag{2}
$$

Here $\mathbb E y=1/2$ and $\mathbb E (y')^2\le1/n$. For $k=n/2$, the event $z>t$ says fewer than $k$ observations are at most $t$. Thus
$$
\Pr(z>t)=\sum_{j=0}^{k-1}\binom nj t^j(1-t)^{n-j}\qquad (0\le t\le1).
$$
Integrating this polynomial against $1$ and $2t$, respectively, gives $\mathbb E z=k/(n+1)$ and $\mathbb E z^2=k(k+1)/((n+1)(n+2))$ by the same beta integral as in Section 1. In particular $\mathbb E (z')^2=1/(4(n+1))$.

Since $m-A=\eta(z'/2-y')$ and $x-A=\eta(z'-y')$, the expectation of the first term on the right of (2) is
$$
-\frac{\eta(n+2)}{4(n+1)\mu}\le-\frac{\eta}{16}.
$$
The positive correction is at most $24\eta^2$. No independence of the median and sample mean has been assumed. We conclude $\mathbb E D\le-\eta/32$. Taking expectations in (1) and interchanging bounded integrals now gives
$$
n^2\int_0^1 h(q)\big(P_n(q)-B_n\big)\,dq
\le -\eta/32+O_h(n^{-1/2}).
\tag{3}
$$

## 3. A fixed quota

For a fixed order and fixed weights, the pivot interval is $(S,S+w]$, so its indicator is left continuous in the quota. Bounded convergence and averaging give left continuity of $P_n$. Ties of raw weights have probability zero.

Suppose $f_n(q)=n^2(P_n(q)-B_n)$ tends to zero for each $q$ in an open interval $I\subset(0,1)$. The sets of $q\in I$ with $|f_n(q)|\le\eta/128$ for all even $n\ge N$ cover $I$ as $N$ varies. Their relative closures also cover $I$. By the Baire category theorem one such closure has nonempty interior, so the corresponding set is dense in a nonempty open subinterval of $I$. Approximation from the left extends the bound to every point of that subinterval. Choose $h$ supported strictly inside it. Its integral against $f_n$ then has magnitude at most $\eta/128$ for every sufficiently large even $n$, contradicting (3). ∎
