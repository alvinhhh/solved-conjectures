# The seven-coupon extremal laws

Let $T$ count independent draws from a fixed distribution until all seven coupons have appeared. Write $F_k=\Pr(T>k)$, with $F_0=1$. Each draw omits exactly $b$ coupons. Describe it by a triple, either the omitted set for $b=3$ or the collected set for $b=4$. The 35 triple probabilities are arbitrary, including zeros.

[Zderzhikov and Shabanov, §8](https://arxiv.org/pdf/2611.38970v1#page=38), propose the following distribution $D(A,h)$. Give a triple $A$ mass $h$ and give each of the four triples in $B=[7]\setminus A$ mass $y=(1-h)/4$. We use $0<h<1$ and allow the endpoints when comparing values. The question is whether these laws are optimal **over the entire simplex**.

## Answer

* In each model exactly 35 laws minimize the mean. They are $D(A,h)$ for arbitrary $A$ and a unique parameter specified below.
* For every fixed integer $k\ge3$, the maximizers of the completion probability are again precisely the $D(A,h)$ at the parameter specified below, with one exception. For three omissions at $k=3$, any division of the complementary mass $1/2$ among the four triples in $B$ works. There are no further maximizers.
* For three omissions, there is one input law such that each member of the proposed family loses to it at draw 3 or draw 380. For both models, after restricting to deadlines $k\ge100$, each input admits a single comparison law in the family that does at least as well throughout. The all-deadline comparison for three collected coupons remains open here.

The arguments below combine the unrestricted inequalities proved in the linked sections with an elementary optimization. The optimization alone would give only attainable values.

## Evaluating a law on the proposed support

Label a triple of $B$ by the point it excludes. With three omissions a word containing both $A$ and a triple of $B$ always succeeds. A word wholly on the $B$ side succeeds exactly when all four labels occur. With three collected coupons we need at least one $A$ and at least two different labels.

These criteria explain the equal weights. Conditional on the positions in $B$, write $u_i$ for the conditional label probabilities. With three collected coupons and $m\ge2$ such positions, the probability of seeing two different labels is $1-\sum_i u_i^m$, uniquely maximized at equal weights. With three omissions and $m\ge4$ positions entirely in $B$, a zero probability makes success impossible. Otherwise average any unequal pair. Condition on all positions and labels outside that pair. If both outside labels occur and $j\ge2$ positions remain, the probability of seeing both labels of the pair is $1-z^j-(1-z)^j$, uniquely maximized at $z=1/2$, where $z$ is the first label's fraction of the pair mass. This conditioning event has positive probability. In all other cases success has probability zero. Thus a maximum on the compact label simplex requires equal weights. At length three no word can use all four labels.

For $k\ge1$, inclusion-exclusion now gives the following failures for $D(A,h)$.

$$
\begin{aligned}
f_{3,k}(h)&=h^k+a_k(1-h)^k,\qquad a_k=4(3/4)^k-6(1/2)^k+4(1/4)^k,\\
f_{4,k}(h)&=(1-h)^k+4(h+y)^k-3h^k-4y^k.
\end{aligned}
$$

In the second line, first count words without $A$. For the other failures, each possible label contributes $(h+y)^k-y^k$, and the all-$A$ word was counted four times.

## The mean

Sum $1+\sum_{k\ge1}f_{b,k}(h)$ by geometric series. This identity for the expectation follows by summing the indicators of $T>k$ and holds also at infinite expectation. The answers are the minima of

$$
\begin{aligned}
M_3(h)&=1+\frac h{1-h}+(1-h)\left(\frac1{1-y}+\frac3{1-3y}-\frac3{1-2y}\right),\\
M_4(h)&=\frac1h+\frac7{3(1-h)}-\frac{16}{3+h}+3.
\end{aligned}
$$

For $b=3$ the unique parameter is the zero of $M_3'$ in $(0,1)$. Each summand of the failure series is convex and the second is strictly convex. The endpoint values $25/3$ and $+\infty$ exceed $M_3(49/100)<297/100$. For $b=4$ the second derivative is positive since $14/[3(1-h)^3]>32/(3+h)^3$. Both endpoints give infinite mean. Clearing the positive denominator of $M_4'$ gives the equation

$$
52h^4-66h^3+117h^2+36h-27=0,\qquad 37/100<h<371/1000.
$$

Here is why the minima apply to every law.

* [Three omitted](OMITTED.md). At a minimizing law the partial derivatives agree on the support. Conditioning on a point of largest omission probability bounds the number of distinct partners of that point by two. Its one support triple therefore uses all the available marginal mass at each of its points. Every other support triple lies in the complement.
* [Three collected](DRAWN.md). Condition on the first draw, leaving four points. A [continuation inequality](CONTINUATION.md) and [two cubic certificates](CERTIFICATE.md) give the lower bound $M_4(h)$ at the stated root. The equality conditions exclude pairs of support triples meeting in one point. They also force two disjoint triples if the mean is finite. A further triple must use the seventh point and two points of one of the sides. Only one side can occur, since otherwise two such triples meet in the seventh point alone.

In either case the support has the required form. The strict label comparisons above apply to a positive-probability event by the fourth or third draw, respectively. Thus unequal weights cannot minimize the mean. Each of the 35 choices of $A$ gives a different law, since $A$ is the unique support triple disjoint from all the others.

## Each deadline separately

Put $t=k-1$. For $b=3$ strict convexity gives $h/(1-h)=a_k^{1/t}$ and the minimum failure $h^t$. For $b=4$ put $x=h/(1-h)$. Then

$$
\frac{f'_{4,k}(h)}{k(1-h)^t}
=3\big[(x+1/4)^t-x^t\big]-(1-4^{-t}).
$$

For $t\ge2$ the right side increases strictly from $4^{1-t}-1<0$ to infinity. Its unique positive zero determines $h$, and the minimum failure is $f_{4,k}(h)$. In both cases the maximum success probability is one minus the minimum failure.

The following proofs give the bounds on the **unrestricted** distribution and classify all equalities. The short-horizon sections that use $r$ for the ratio of the distinguished mass to a single complementary mass have $r=4h/(1-h)$.

| Draws | Three omitted | Three collected |
|---|---|---|
| 3 | [Centered incidence inequalities](FIRST.md) give success $3/4$ | [The same inequalities](FIRST.md) give success $1/3$ |
| 4–5 | [Four and five](OMIT45.md) | [Four](DRAW4.md) and [five](DRAW5.md) |
| 6–8 | [Marginal bounds, also covering five](SHORT.md) | [Six](DRAW6.md), [seven](DRAW7.md) and [eight](DRAW8.md) |
| 9–99 | [Projection to a partition](MIDDLE.md) | [Nine](DRAW9.md), [10–12](DRAW10.md) and [13–99](DRAW13.md) |
| At least 100 | [Simultaneous comparison](TAIL.md) | [Simultaneous comparison](TAIL.md) |

In the last row the comparison is strict for inputs outside the family. Hence the preceding parameter optimization gives every optimizer there as well. The [two-pair argument](PAIRS.md) used in that proof covers all deadlines for its restricted class of inputs.

## Why pointwise optimality does not give simultaneous comparison

Take three omissions. Split the probability equally between the sides $1237$ and $4567$. On each side give mass $1/96$ to each triple containing 7 and the remaining $45/96$ to the other triple. Three draws on the same side always fail. In a mixed word only coupon 7 can be missing, so

$$
F_3=2(1/2)^3+(6/96)^3-2(3/96)^3
=\tfrac14+3(1/128)^2.
$$

Every proposed comparison has failure $1/4+3(h-1/2)^2$ there. Matching the input requires $h\ge63/128$. But every coupon in the input has omission probability at most $47/96$, and repeating the distinguished triple always fails. At draw 380 the comparison therefore has failure at least $(63/128)^{380}>7(47/96)^{380}\ge F_{380}$. The strict inequality follows by retaining the terms of degrees zero through four in $(1+1/188)^{380}$, whose sum exceeds $\sum_{j=0}^4 2^j/j!=7$. See [the general witness and the formal proof for $v=1/96$](WITNESS.md).

This obstruction uses the order of the quantifiers. For each deadline one can choose an optimal law from the family. For this input no one choice works for all deadlines.

## Sources and verification

The family and the two-draw optimizer class are due to [Zderzhikov and Shabanov](https://arxiv.org/pdf/2611.38970v1#page=7). [Schilling](https://publikationen.bibliothek.kit.edu/1000117773/64185860#page=79) had already found the numerical candidate for three collected coupons. The mean proof for that case establishes the seven-coupon instance of her broader conjecture. The result here concerns unrestricted optimality and equality, with no claim to settle her conjecture for larger sets.

The [verification guide](README.md#verification) separates the Lean theorems from the written arguments and exact finite certificates. Estimates in decimals are never needed to decide a sign.
