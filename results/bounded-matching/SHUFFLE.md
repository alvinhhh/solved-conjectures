# A quantitative gap via hidden permutations

Write $d\ge 2$ and $a=1-1/d$. The following argument brings the layered upper bound for Ranking in [Xu, Lemma 20, Appendix H.4](https://arxiv.org/pdf/2610.17545#page=34) to **every randomized integral online policy**. It uses Xu's grid and scalar recurrence. The change in the input distribution is that the way each group feeds the next layer is hidden until after the decision. The result in the [main proof](PROOF.md) is independent of this argument.

For every positive integer $L$, put
$$
 u_0=1,\qquad
 u_{k+1}=u_k-\frac{1-(1-u_k)^d}{d},\qquad
 R_L=1-\frac1d\sum_{k=0}^{L-1}a^k u_{k+1}.
$$
Then
$$
 I(d)\le \inf_{L\ge1} R_L\le R_d\le 1-a^d-\frac{a^{2d-1}}{d^2}.
$$
The last term subtracted is asymptotic to $e^{-2}/d^2$. For each fixed $d$, the same upper bound holds for every policy, so taking a supremum over policies preserves the positive deduction. This is a lower bound on the size of the gap. It gives no matching upper bound on the size of the gap for optimal randomized policies.

## A distribution fixed before play

There are $d^L$ labelled offline vertices, initially in the slots $[d]^L$ according to a fixed bijection. In layer $j=1,\ldots,L$ the active slots have their first $j-1$ coordinates in $[d-1]$. Group them by varying coordinate $j$ alone. Each group supplies a single arrival adjacent to its current $d$ labels. Process the groups in a fixed order. After revealing the group and taking the decision, apply a fresh uniform permutation to the labels within its slots. Retire the label now in the slot with coordinate $j$ equal to $d$. At the end give each surviving slot one singleton arrival.

Each permutation may be sampled before the input begins. The sequence of neighborhoods depends only on these permutations, never on any matching decision. Its length is $d^L$, since each arrival removes exactly one label, including the terminal singletons. Each arrival could have been matched to its retired label, so the optimum is $d^L$. Each online degree is at most $d$ and each offline degree at most $L+1$. No future permutation is revealed to the policy. Labels and the actual neighborhoods revealed so far can be used without restriction.

A related symmetry appears in [Chierichetti, Giacchini, Panconesi and Vattani, Definition 8 and Theorem 9](https://drops.dagstuhl.de/storage/00lipics/lipics-vol334-icalp2025/LIPIcs.ICALP.2025.58/LIPIcs.ICALP.2025.58.pdf#page=10). Their input draws independent neighborhoods with replacement and a random draw count $D$ with $\Pr(D>r)=1/r$ for integers $r\ge1$. Their greedy reduction exploits symmetry of the future ads. Here the group order is fixed, only degrees $d$ and $1$ occur, and neighborhoods depend on past permutations. The proof of symmetry below conditions on the information available before each local permutation.

## The common law for greedy policies

It suffices to bound greedy policies, meaning those matching whenever possible. Simulate any given policy and keep its choices in a virtual matching. If its choice is free in the real matching take that choice. Otherwise, including when the virtual policy skips, take any free neighbor if one exists. The real used-label set contains the virtual one by induction. This couples the two on every input and every random tape.

Call a slot occupied when its current label is matched. In a group that arrives with $b$ occupied slots, any greedy policy leaves exactly $\min(b+1,d)$ occupied. Conditional on all prior permutations, the policy's tape and its current action, the occupied outgoing slots form a uniform subset of this size. Indeed the independent permutation for this group has yet to be revealed, even if the policy knows the distribution. The last slot is removed only after this permutation.

Record each group's incoming indicators and its outgoing indicators after permutation, including the retired indicator. Exclude the intermediate indicators immediately after the choice. For $m=\min(b+1,d)$, exactly $m!(d-m)!$ permutations give any specified outgoing $m$-subset. The conditional transition probabilities therefore depend only on $b$. Induction over the ordered groups shows that the recorded process has the following law for every greedy policy. Give each group an independent random ordering of its slots. Output the first $\min(b+1,d)$ slots of that ordering as occupied and the remainder as free. This identifies the joint law on the shuffled grid across greedy policies. It does not identify it with the joint law of Ranking on the deterministic grid.

## The recurrence

For a group in layer $k+1$, its $d$ input slots have different values of coordinate $k+1$. Up to that point, only coordinates $1,\ldots,k$ varied in any earlier group. Thus the $d$ input indicators are functions of disjoint sets of independent orderings in the policy-free process. The coordinate slices are isomorphic. By induction each active input is free with the same probability $u_k$, and all inputs **within the group** are independent. Distinct groups in a layer need not be independent.

The expected number of free slots in this group drops by the probability that it has at least one free input, namely $1-(1-u_k)^d$. By the uniform permutation, each outgoing slot, including the one about to be retired, is free with probability $u_{k+1}$ as displayed above. Greedy fills every surviving free slot at the end. Unmatched labels therefore consist exactly of the free retired slots from the internal layers. There are $d^L a^k/d$ retirements in layer $k+1$. Linearity of expectation gives the exact greedy ratio $R_L$ against this distribution. For each randomized policy $A$ and each depth $L$, averaging over the common input distribution gives a fixed stream $\sigma_{A,L}$ on which $A$ has expected size at most $d^L R_L$. The stream can depend on $A$. For repetitions on fresh labels, fix the tape and all earlier blocks. Each new block still has the same independent input law, so the bound sums even with persistent memory. An additive allowance independent of input size vanishes in the limit.

## An explicit loss

For $0\le k\le d$, the recurrence gives $u_k\ge1-k/d$. Also the map
$$
 T(x)=x-\big(1-(1-x)^d\big)/d
$$
is nondecreasing on $[0,1]$ since $T'(x)=1-(1-x)^{d-1}\ge0$. Consequently
$u_d=T(u_{d-1})\ge T(1/d)=a^d/d$.
Substituting the linear lower estimates alone in $R_d$ gives $1-a^d$, since
$$
 \frac1d\sum_{k=0}^{d-1}a^k\left(1-\frac{k+1}{d}\right)
 =\frac1d\sum_{j=1}^{d-1}(1-a^j)=a^d .
$$
Replacing just the last zero term by the stronger bound for $u_d$ subtracts at least $a^{2d-1}/d^2$ more. In particular the strict comparison holds on a fixed input distribution with $d^d$ arrivals. For $d=3$ two layers alone already give $R_2=511/729<19/27$ on nine arrivals. The sequence $R_L$ decreases and the difference from its limit is at most $a^L$ by geometric summation. That limit is the expression in Xu's lemma. No equality with $I(d)$ for $d\ge3$ is asserted.

### Both degrees bounded by $d$

For $d\ge3$ one can also take $L=d-1$. The omitted last term of the linear comparison is zero. Using $u_{d-2}\ge2/d$ gives $u_{d-1}\ge T(2/d)=1/d+(1-2/d)^d/d$. Hence
$$
 R_{d-1}\le1-a^d-\frac{a^{d-2}(1-2/d)^d}{d^2}<1-a^d .
$$
These instances have $d^{d-1}$ arrivals and degree at most $d$ on **both** sides. At $d=2$ this last strict inequality disappears, so the one-sided statement uses the longer depth.
