# A gap of order $1/d$ by regrouping

[Statement and model](README.md) · [Basic separation](PROOF.md) · [Lean proof](../../lean/DegreeRegroup.lean)

Fix an integer $d\ge2$ and put $a=1-1/d$. In the unweighted online bipartite matching model of [the basic proof](PROOF.md), let $F(d)$ and $I(d)$ denote the optimal fractional and randomized integral competitive ratios. Then

$$
 I(d)\ \le\ 1-a^d-\frac1{119d}
 \ =\ F(d)-\frac1{119d}.
$$

Take suprema over all pure multiplicative guarantees against the maximum matching on each fixed finite input of online degree at most $d$. The offline degree in this definition is unrestricted. Each arrival reveals its neighborhood and calls for an irrevocable decision. The policy may depend on the offline set and the horizon. The adversary knows the policy and can use its probability law when fixing the input. The input is independent of the realized private coins.

**Finite form.** There is a fixed offline set of $N=d^{2d}$ labels such that every randomized integral policy has a fixed input of $N$ arrivals on which its expected size is at most $N(1-a^d-1/(119d))$. The input has a perfect matching, online degree at most $d$ and offline degree at most $2d$. The policy may know the set, the horizon and these promises.

The result sharpens the strict separation in [the original argument](PROOF.md). The earlier construction has offline degree at most $d+1$, with fewer layers and labels for $d\ge3$. Both constructions have 16 vertices per side and two group layers at $d=2$. Here a quadratic score converts fluctuations in the number of free labels into a loss estimate. The [$1-1/e$ guarantee of Ranking](https://ics.uci.edu/~vazirani/KVV.pdf) implies

$$
 \frac1{119d}\le F(d)-I(d)\le e^{-1}-a^d=\frac1{2ed}+O(d^{-2}).
$$

The exact leading constant is undetermined. For the finite Ranking guarantee see also [Devanur, Jain and Kleinberg](https://epubs.siam.org/doi/10.1137/1.9781611973105.7). The [asymptotic guarantee of Karp, Vazirani and Vazirani](https://ics.uci.edu/~vazirani/KVV.pdf#page=5) already suffices. Pad with isolated vertices to equalize side sizes and concatenate $q$ disjoint copies of any fixed instance with positive optimum. The restriction of a uniform ranking to each copy is uniform. Both expected size and optimum scale by $q$, so dividing by $q$ and taking $q$ to infinity removes the sublinear term. The expansion above follows from that of $\log(1-1/d)$.

## Rows and retirements

Use $m=2d-1$ layers for $d\ge3$ and $m=2$ for $d=2$. Start with $N/d$ disjoint rows of $d$ labels. In each layer reveal one arrival per row with that row as its whole neighborhood. Retire one label of each row after the layer. A retirement only limits the construction of later neighborhoods. The policy receives no extra signal. Within every block of $d$ rows, regroup the remaining labels into $d-1$ rows of size $d$, as specified below. The number of rows after $t$ layers is $d^{2d-1-t}(d-1)^t$, divisible by $d$ before each regrouping. After all layers give each surviving label a singleton arrival.

Matching each row arrival to its retired label and each singleton to its own label uses every label exactly once. This proves the size and perfect matching claims. A label appears at most once in each layer and at most once more in a singleton. This retirement construction builds on [Azar, Cohen and Roytman, Theorem 2](https://arxiv.org/pdf/1604.01697#page=9). We will control the second moment of a row's free count by choosing how to regroup.

## A local inequality

Measure loss in units of $d$ per unmatched label. For a row with $s$ free labels **after** service, give it a score

$$
 P(s)=o+Ls+c\,s(s+1).
$$

Before its arrival the score at free count $x$ is $P(x-1)$. For $L,c\ge0$, this pre-service score never exceeds the post-service score. Indeed $x\le s+1$ and $x(x-1)\le xs\le(s+1)s$. This works even if $x=0$ or the policy skips. No restriction is placed on $o$.

Write

$$
 \delta=1-\frac2d-\frac{2}{d^2},\qquad
 K_b=\frac{4b}d-2+\frac4d+\frac{2}{d^2},\qquad
 B_b(s)=\delta s(s+1)+K_b s-\frac{2b^2}d .
$$

We use $P$ for the next layer and $Q$ for the current one. A sufficient condition to transfer the score backwards through a regrouping is $c\ge0$ and, for $0\le s\le d$,

$$
 Q(s)\le s+a\bigl(o+L(s-1)+cB_b(s)\bigr). \tag{1}
$$

Here $b$ is any common real parameter. The precise conclusion is that the current expected post-service score is at most $d$ times the expected number of free labels retired now plus the next expected pre-service score.

To prove it, fix the current free indicators $z_{ij}\in\{0,1\}$ in a $d$-by-$d$ block, with indices modulo $d$. Put $s_i=\sum_j z_{ij}$ and $T=\sum_i s_i$. Average over three independent uniform indices $k,h,\ell$. Row $k$ is the donor. For each $i\ne k$ retire $(i,h)$ and replace it in row $i$ by $(k,i+\ell)$. Retire $(k,k+\ell)$ as well. The cyclic shift is bijective for every $d$. The new row $i$ has free count

$$
 y_i=s_i-z_{ih}+z_{k,i+\ell}.
$$

At fixed $k$ and $i\ne k$, the two sampled indicators are independent under this average, with means $s_i/d$ and $s_k/d$. Hence

$$
 \mathbb E_{h,\ell} y_i=a s_i+s_k/d,\qquad
 \mathbb E_{h,\ell} y_i(y_i-1)=(1-2/d)s_i(s_i-1)+2a s_i s_k/d.
$$

Summing over the new rows and averaging over $k$ gives $\mathbb E\sum_{i\ne k}y_i=aT$. For the quadratic term use $\sum_{k}\sum_{i\ne k}s_i s_k=T^2-\sum_i s_i^2$ to obtain

$$
\begin{aligned}
 \mathbb E\sum_{i\ne k}y_i(y_i-1)
 &=a\left((1-2/d)\sum_i s_i(s_i-1)+\frac{2}{d^2}\left(T^2-\sum_i s_i^2\right)\right)\\
 &=a\sum_i B_b(s_i)+\frac{2a}{d^2}(T-db)^2 .
\end{aligned}
$$

The free count retired is $T-\sum_{i\ne k} y_i$. Thus the mean of $d$ times this count plus $\sum_{i\ne k}P(y_i-1)$ is exactly

$$
 \sum_i\bigl[s_i+a(o+L(s_i-1)+c B_b(s_i))\bigr]
 +\frac{2ac}{d^2}(T-db)^2 .
$$

The last term is nonnegative, proving the desired inequality on average for this matrix.

**Choosing a fixed input.** Fix the policy and the neighborhoods through the current layer. Average the matrix inequality over the law of the policy's occupied set at this prefix. Interchange the two finite sums. Some one triple then works in expectation over the policy. Choose such a triple separately for each block using this same law. The scores add even for arbitrarily correlated blocks. The choice uses no outcomes of a run. Continuing this deterministic selection from prefix to prefix fixes one complete input before any private random bits are drawn. A policy defined only on promised inputs can skip forever starting at the first prefix that has no promised completion. This extension gives the total prefix laws used in the proof.

Because a layer's rows are disjoint, serving another row leaves a row's free count unchanged. Each free label retired now stays free. Sum the service and transfer inequalities with zero continuation at the singleton stage. Singleton skips can only add misses. If $P_*$ is the first post-service score, the resulting lower bound on the final expected **fraction** of unmatched labels is

$$
 \frac{(N/d)\,P_*(d-1)}{dN}=\frac{P_*(d-1)}{d^2} . \tag{2}
$$

## Scores for the last $d$ layers

Suppose $d\ge3$. Put $D=5-3/d$, $r=1-D/(d+1)$ and $c_n=(1-r^n)/D$. Starting with zero, take $P_n(s)=c_n s(s+1)$ for $n=0,\ldots,d$, in order backwards. We have $0\le r<1$, $0\le\delta\le1$ and $0\le c_n\le1/4$. For (1) use $b=0$, $P=P_n$, $Q=P_{n+1}$. Set

$$
 u=c_{n+1}-c_n=(1-Dc_n)/(d+1)\ge0.
$$

It suffices, after factoring out $s$, to show

$$
 \bigl(c_n(1-a\delta)+u\bigr)(s+1)-a c_n K_0\le1 .
$$

The left side is nondecreasing and equals $1$ at $s=d$, since $(1-a\delta)(d+1)-aK_0=D$.

For the final coefficient, $r=a(d-3)/(d+1)\le a^5$ by clearing denominators, using $2d^3+2d^2-3d+1\ge0$. With $v=1/(d-1)$ the first four binomial terms of $(1+v)^d$ sum to $8/3+3v/2-v^2/6\ge8/3$. Thus $r^d\le(3/8)^5<1/119$, whence

$$
 c_d\ge\frac{118}{119\cdot5}. \tag{3}
$$

## Scores for the first $d-1$ layers

Starting with $P_d$, extend backwards for $b=1,\ldots,d-1$ by taking equality in (1). A step changes $(o,L,c)$ to

$$
 \bigl(a(o-L-2cb^2/d),\ 1+a(L+cK_b),\ a\delta c\bigr).
$$

The new linear coefficient is nonnegative because $K_b\ge-2$, $L\ge0$ and $0\le c\le1/4$. The new curvature remains in $[0,1/4]$.

Write $w_j=2(j/d)(1-j/d)$. The identity $B_b(b)=b(b-1)+w_b$ gives $Q(b)=b+a(P(b-1)+cw_b)$. Consequently the score at $s=b$ after $b$ such steps is

$$
 d(b+1-d)+d^2a^{b+1}
   +a^b c_d\sum_{j=1}^b\delta^{j-1}w_j. \tag{4}
$$

Indeed the expression vanishes at $b=0$, and the curvature before step $b$ is $(a\delta)^{b-1}c_d$. The first two terms obey the recurrence $v_b=b+av_{b-1}$.

For $i+j=d-2$ we use

$$
 a^{d-1}(\delta^i+\delta^j)\ge\frac{30d^2}{118(d^2-1)}=:T_d. \tag{5}
$$

By the arithmetic-geometric mean inequality it suffices to show $T_d^2\le4a^{2(d-1)}\delta^{d-2}$. For $d=3,4,5$ the right side is at least $64/729$ by substitution and $T_d\le135/472$. For $d\ge6$ put $h_n=(2n-1)/(2n+1)$. Clearing denominators yields $a\ge h_{d-1}$ and $\delta\ge h_{d-2}^2$. The elementary bound $h_n^n\ge4/11$ for $n\ge3$ then gives a lower bound $32/121\ge T_d$ on the left side of (5).

To check the elementary bound, set $v=2/(2n-1)$ and let

$$
 A_k=1+kv+\frac{k(k-1)v^2}{2}
 +\frac{k(k-1)(k-2)v^3}{6}
 +\frac{k(k-1)(k-2)(k-3)v^4}{18}.
$$

For $0\le k<n$ the difference $A_{k+1}-(1+v)A_k$ is $k(k-1)(k-2)v^4(1-(k-3)v)/18\ge0$. Hence $h_n^{-n}\le A_n$. Finally

$$
 \frac{11}4-A_n=
 \frac{16n^3(n-3)+8n(4n-9)+63}{36(2n-1)^4}\ge0 .
$$

Now write $S=\sum_{j=1}^{d-1}\delta^{j-1}w_j$. Reflecting the sum by $j\mapsto d-j$ preserves the weights, so (5) gives

$$
 2a^{d-1}S\ge T_d\sum_{j=1}^{d-1}w_j
 =T_d\,\frac{d^2-1}{3d}=\frac{10d}{118}.
$$

By (3) and (4), $P_*(d-1)\ge d^2 a^d+d/119$. Substitution in (2) proves the claim.

## Degree two and the supremum

For $d=2$ use only two layers before singletons. Set the last post-service score to $P(s)=s(s+1)/3\le s$ on $[0,2]$, which works against zero continuation. With $b=1$ use equality in (1) for the first score. This gives $P_*(s)=(-2+16s-s^2)/12$. Its curvature is negative, which is harmless because only $P$ is used as the continuation in the averaging step. The polynomial $P_*$ is increasing on $[-1,2]$, so the service inequality still holds. Formula (2) gives a missed fraction at least $13/48>1/4+1/238$. The [exact degree-two result of Bhangale, Chakraborty and Harsha](https://arxiv.org/pdf/2511.16025) is stronger.

Every guaranteed integral ratio must satisfy the same upper bound on the fixed horizon $N$. Taking its supremum preserves the deduction $1/(119d)$. The fractional optimum follows from [the basic proof](PROOF.md), completing the separation.

## Fixed additive errors

For every positive integer $k$ start with $kN/d$ rows. Each layer now has exactly $k$ times as many rows as before, and the argument applies to the joint law of the whole policy. No independence between copies is required. If a guarantee of the form $r\,\mathrm{OPT}-C$ holds for every size, with $C$ fixed, then

$$
 \left(r-F(d)+\frac1{119d}\right)kN\le C
$$

for every $k$. Therefore $r\le F(d)-1/(119d)$ even with this allowance.

## Formal scope

In [DegreeRegroup.lean](../../lean/DegreeRegroup.lean) the declarations are in `DegreeGap.Flow`. The private identity `prize_total` multiplies the average by $d^3$. The public inequality `transfer_mean` assumes nonnegative linear coefficient and curvature for the continuation, as required for service. Its averaging step uses only the sign of the curvature. The choice against the fixed law and the recursive construction are `regroup` and `play`. The price bound for $d\ge3$ is `strong_price`. The finite input, both degree bounds, perfect matching and expected loss appear in `obstruction`. The stronger numerical calculation and the bound of three visits for degree two are properties of the construction. The declaration states the uniform bounds. The multiple-size and additive-error versions are `obstruction_multiple` and `additive_bound`. The competitive ratio conclusion is `degree_rate`, using the exact fractional optimum from [BoundedMatching.lean](../../lean/BoundedMatching.lean). The asymptotic comparison using Ranking is separate from these formal statements.
