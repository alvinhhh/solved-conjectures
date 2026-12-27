# Two pairs that always occur together, all horizons

**Theorem.** In either seven-coupon model of Zderzhikov–Shabanov §8, suppose there are two disjoint pairs $P,Q$ such that the two members of each pair are always selected together or neither is selected. Write $J$ for the three remaining coupons. Every positive-mass selected triple is $P\cup\{j\}$, $Q\cup\{j\}$, or $J$, with respective probabilities $a_j,b_j,z$. Put
$$
 \alpha=\sum_j a_j,\qquad \beta=\sum_j b_j,\qquad
 h=(\alpha+\beta)/2=(1-z)/2.
$$
If $h>0$, the proposed family member of mass $h$ on its three-coupon block dominates this input **simultaneously for all draw counts**. If $h=0$, every family member dominates. For omitted triples the comparison is strict at every $k\ge4$, and for drawn triples at every $k\ge3$. In particular both mean comparisons are strict, including when the input mean is infinite.

**Common construction.** First compare with a law selecting a disjoint block $A$ with probability $h$ and four triples inside its complement $B$ with respective masses
$$
 z,\ h/3,\ h/3,\ h/3.
$$
Label each $B$ triple by the member of $B$ absent from it. Then average the four label probabilities at fixed total $h+z$. This last step weakly improves all horizons in both models. For omitted triples, conditional on all draws being $B$ triples we want all four labels, for which averaging any two probabilities helps by conditioning on the number of those two labels. For drawn triples, conditional on at least one draw of $A$, we want at least two labels among the $B$ draws, so use convexity of the power sum. Uniform averaging follows by iterating pairwise averaging to convergence, or by maximizing at fixed total and choosing a maximizer minimizing the sum of squares.

**Omitted triples.** For $k\ge1$ put $c_j=a_j+b_j$. Inclusion-exclusion over the two pairs and three singles gives the input failure probability
$$
 \alpha^k+\beta^k+\sum_{j\in J}\big((z+c_j)^k-a_j^k-b_j^k\big)-2z^k.
$$
Indeed the singleton events overlap only when every triple is $J$, and simultaneous omission of one pair and a singleton requires repeating their exact triple. Since $a_j^k+b_j^k\le c_j^k$, and $x\mapsto(z+x)^k-x^k$ is convex for $x\ge0$, this is at least
$$
 2h^k+3(z+2h/3)^k-3(2h/3)^k-2z^k .
$$
For the intermediate law the failure probability is $h^k$ plus the probability of all $B$ draws with at least one label unseen. Inclusion-exclusion gives
$$
 2h^k+3(z+2h/3)^k-3(z+h/3)^k
 -3(2h/3)^k+3(h/3)^k+z^k.
$$
The difference between the lower bound and this value is $3[(z+h/3)^k-z^k-(h/3)^k]\ge0$. When $hz>0$ it is strictly positive for $k\ge2$. When $z=0$, the intermediate law has an impossible fourth label, so averaging improves strictly for $k\ge4$.

**Drawn triples.** Assume $h>0$, and condition on the positions of the draws of $J$ under the input, coupled with the special label of mass $z$ under the intermediate law. If any such position occurs and there are $n$ other positions, input success requires seeing both pair types among those $n$ positions. Their conditional masses are $\alpha/(2h),\beta/(2h)$, so fair types maximize that probability, also when $n=0$ and it is zero. In the intermediate law the two fair types are $A$ and the three ordinary labels combined. Seeing both, with the special label already observed, guarantees success.

If there are no special positions, input success requires seeing all three singleton labels. Its conditional probability is at most $1-3(2/3)^k+3(1/3)^k$ for $k\ge1$, by uniform averaging. In the intermediate law we need $A$ (probability $1/2$ per draw) and at least two distinct ordinary labels (each of probability $1/6$). The conditional success probability is
$$
 1+(1/2)^k-3(2/3)^k+3(1/6)^k .
$$
Indeed subtract the all-ordinary sequences, the all-$A$ sequence and the sequences using $A$ and exactly one ordinary label. The advantage over the input upper bound is $(1/2)^k-3(1/3)^k+3(1/6)^k$, positive for $k\ge3$ since $(3/2)^3>3$. The no-special event has probability $(2h)^k>0$.

At $k=0$ both fail, and fewer than three drawn triples never cover seven coupons. When $h=0$ the input is deterministic and never succeeds. The strict mean claims follow by summing failure probabilities. $\square$

**Consequence for balanced laws.** If all seven selection marginals are $3/7$, then grouping coupons with identical selection indicators gives groups of size at most three. Any group of size three forces the balanced proposed family by the four remaining marginal equations. There cannot be three disjoint pairs since each is selected with probability $3/7$ and a triple fits only one. Thus every balanced law with at most five distinct coupon indicators is dominated at every horizon by the balanced proposed family. The two-pair result above is stronger since it imposes no balance.
