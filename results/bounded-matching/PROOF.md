# A strict degree gap for online bipartite matching

The argument below proves strict separation. For the bound $F(d)-I(d)\ge 1/(119d)$, see [the regrouping proof](REGROUP.md). The [guide to the results](README.md) covers finite sizes, degree caps and vertex weights.

For every integer $d\ge2$, the best randomized integral competitive ratio on unweighted bipartite graphs of online degree at most $d$ is strictly below the best fractional ratio. In the notation of [Bhangale, Chakraborty and Harsha, §6](https://arxiv.org/pdf/2511.16025#page=16), put $a=(d-1)/d$. Then

$$
 I(d) < F(d) = 1-a^d .
$$

This answers the separation conjecture. The proof does not determine the value of $I(d)$ for $d\ge3$. The $d=2$ separation and the exact integral value for $d=2$ are due to Bhangale, Chakraborty and Harsha. The fractional guarantee and underlying geometric potential are due to [Buchbinder, Jain and Naor, §5.1, Theorem 5.1](https://theory.stanford.edu/~tim/f07/bjn.pdf#page=9). [Azar, Cohen and Roytman, Theorem 2 of the preprint](https://arxiv.org/pdf/1604.01697#page=10) obtained the matching non-strict upper bound. They partition into groups of size $d$, remove one bidder with greatest residual budget from every group, and end with singleton requests. We use that construction with one additional group layer and an explicit second-layer obstruction. [Pan Xu, Lemma 20 and Appendix H.4](https://arxiv.org/pdf/2610.17545#page=34) uses layers of $d$-way groups with one retirement per group to upper-bound Ranking. The issue for a general algorithm is that its decisions across groups may be correlated. Our proof uses the algorithm's marginal probabilities to choose the retirements and its joint distribution once, to force a loss in the second layer.

## Model

There are $N$ labelled offline vertices, each with capacity one. An arrival reveals the set of its neighbors. The algorithm may assign at most one unit to those neighbors, respecting residual capacities. An integral decision either skips the arrival or matches one free neighbor. Decisions are irrevocable. The benchmark is the maximum cardinality of an offline matching. The input is fixed independently of any random choices made in the run. The lower-bound instances have $N$ arrivals, a perfect offline matching and offline degree at most $d+1$. The algorithm may know $N$. Each ratio is the supremum over policies of the infimum over inputs of positive optimum of expected size divided by that optimum. For fractional matching, size means total mass. Averaging a randomized fractional policy at each prefix gives a feasible deterministic load policy with the same expected size.

## A deterministic input against a random policy

Fix an arbitrary randomized online policy. For each possible prefix, its probability of having matched vertex $v$ is $x_v$. These numbers are determined by the policy and the prefix. They do not require observing any random bit used in a run.

Use $N=4d^d$ vertices, initially active. Run $d$ layers. If $s$ vertices are active, partition them into $s/d$ groups of size $d$ and present one arrival per group, with the group as its neighborhood. After each arrival retire a group member with **least** updated $x_v$. No later arrival uses it. This leaves $as$ active vertices. The sizes $4d^{d-t}(d-1)^t$ after $t$ layers ensure integrality at each step. After the last layer give each survivor a singleton arrival. Matching each group arrival to the vertex it retired and each singleton to its neighbor is a perfect matching. In particular there are $N$ arrivals.

Let $z$ be the sum of $x_v$ on the active set before a layer, and $g$ the expected gain during that layer. The next active sum $z'$ satisfies

$$
 z'\ge a(z+g), \qquad g\le s/d .
$$

Indeed each retirement discards at most one $d$th of its group's updated sum. The groups are disjoint. This argument also applies to fractional loads, including expected fractional loads.

When $t$ layers remain, including the next one, the expected additional gain is at most

$$
 B_t(s,z)=s-a^t(z+ts/d).
$$

For $t=0$ the singletons contribute at most $s-z$. In the inductive step,

$$
 g+B_{t-1}(as,z')\le B_t(s,z)-(1-a^t)(s/d-g).
$$

The identity follows by replacing $z'$ by $a(z+g)$ and using $a+1/d=1$. This proves $F(d)\le1-a^d$. For integral policies we now force a uniform loss. We do not assume that a policy matches whenever it can.

Set $\eta=1/((N+1)2^N)$. If the first layer loses at least one expected match against $N/d$, the displayed deduction is at least $\eta/d$. Otherwise the expected number of matched survivors exceeds $a(N/d-1)\ge d$. Indeed $N/d\ge4d$ and $a\ge1/2$.

The actual matched survivor set is random. Some particular set of at least $d$ vertices must have probability at least $\eta$. Otherwise its expected size would be at most

$$
 d-1+N 2^N\eta < d ,
$$

by separating the outcomes of size below $d$ from the at most $2^N$ others. Start layer two with any $d$ vertices of that particular set, and partition the rest arbitrarily. The first arrival in that layer fails with probability at least $\eta$, so that layer's deduction is at least $(1-a^{d-1})\eta\ge\eta/d$. In either case

$$
 I(d)\le 1-a^d-\frac{\eta}{dN}.
$$

The deduction depends on $d$ alone and is positive, so the supremum over policies cannot reach the fractional value. Every step of input generation uses distributions at fixed prefixes, never the actual matched set. The construction can be performed in full before any run. In particular, the bad input may depend on the policy, but it is the same for all random seeds. The construction also repeats on disjoint blocks, since unconditional probabilities at the next prefix account for any dependence on earlier blocks. Thus allowing a fixed additive constant in the competitive guarantee would not remove the strict gap.

## Fractional guarantee

Here is a continuous water-filling proof of the known fractional guarantee. It uses a rescaling of the geometric potential of Buchbinder, Jain and Naor. Their algorithm groups bidders by discrete levels. Write $C=1-a^d$ and let $f$ be the piecewise affine interpolation of
$f(j/d)=a^{d-j}-a^d$ for $0\le j\le d$. Its slopes are nonnegative, nondecreasing and at most one. For $1/d\le h\le1$,

$$
 d(f(h)-f(h-1/d))=f(h)+1-C.
$$

It suffices to check the identity at the mesh points since both sides are affine between them.

On an arrival with at most $d$ neighbors, raise their smallest loads together until one unit has been allocated or all neighbors reach one. More precisely choose $h\in[0,1]$ with $\sum_i(h-x_i)_+=1$ over the neighbors, or $h=1$ if that sum at one is less than one. Replace each neighboring load by $\max(x_i,h)$. Book an offline value $f(x_i)$ at each vertex and an online value equal to the mass just assigned minus the increase of the sum of the offline values. The slope bound makes the online value nonnegative.

If the assigned mass is below one, every neighbor now has offline value $C$. Otherwise $h\ge1/d$. Pad the list of positive increases $b_i$ with zeros to length $d$. The sum is one. Convexity gives

$$
 \sum_i(f(h)-f(h-b_i))\le d(f(h)-f(h-1/d))=f(h)+1-C .
$$

Consequently the online value is at least $C-f(h)$ and each neighbor has offline value at least $f(h)$. The two values on every edge therefore sum to at least $C$ upon arrival and retain this property. Summing on an offline matching gives a lower bound of $C$ times its size on the total assigned mass, since every nonnegative value is counted at most once and the bookkeeping telescopes.
