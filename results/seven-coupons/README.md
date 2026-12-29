# Optimal collection laws for seven coupons

**🟢 Partial Lean with computer-assisted proof · Unrefereed · 27 December 2026 UTC · Expanded 29 December 2026 UTC**

[Catalogue](../../README.md) · [Proof](PROOF.md) · [Question](https://arxiv.org/pdf/2611.38970v1#page=38) · [Three-draw theorem](../../lean/SevenAnswer.lean) · [Checks](verify.py)

Seven coupons are collected in independent rounds using the same law every time. In each round exactly $b$ coupons are omitted, and the rest are collected. Let $T$ be the number of rounds until every coupon has been collected. The law can give zero probability to any number of the 35 possibilities.

In [§8, p. 38](https://arxiv.org/pdf/2611.38970v1#page=38), Zderzhikov and Shabanov describe a family of laws for $b=3,4$. Choose a triple $A$ and a parameter $h$. Select $A$ with probability $h$, and each triple in its four-point complement with probability $(1-h)/4$. For $b=3$ the selected triple is omitted. For $b=4$ it is collected. We optimize over **all** laws.

## Expected time

Both problems have a unique solution up to relabeling. In each case it belongs to the proposed family.

| Omitted per draw | Optimal $h$ | Minimum $\mathbb E T$ | Exact proof |
|---|---:|---:|---|
| 3 | $0.4875213123\ldots$ | $2.9692681641\ldots$ | [Omitted triples](OMITTED.md) |
| 4 | $0.3702945655\ldots$ | $4.6586294412\ldots$ | [Drawn triples](DRAWN.md) |

The first proof uses the derivative of the mean on the support of a minimizing law. A point with largest omission probability must have just two partners in the triples through it. This forces an isolated triple. The second proof combines a [continuation bound](CONTINUATION.md) with [two exact cubic inequalities](CERTIFICATE.md). It includes the $n=7$ case of [Schilling's Conjecture 6.2.2](https://publikationen.bibliothek.kit.edu/1000117773/64185860#page=81).

## Completion by a fixed draw

For every integer $k\ge3$ we determine $\max \Pr(T\le k)$ and every law attaining it. The optimum depends on the horizon.

| Omitted per draw | $k$ | Maximum or proof |
|---|---|---|
| 3 | 3 | [$3/4$](FIRST.md) |
| 3 | 4 and 5 | [Exact finite inequalities](OMIT45.md) |
| 3 | 5 through 8 | [Marginals and three neighbors](SHORT.md) |
| 3 | 9 through 99 | [Projection onto a partition](MIDDLE.md) |
| 4 | 3 | [$1/3$](FIRST.md) |
| 4 | 4, 5 and 6 | [Four](DRAW4.md), [five](DRAW5.md) and [six](DRAW6.md) |
| 4 | 7 | [Seven-draw certificate](DRAW7.md) |
| 4 | 8 and 9 | [Eight](DRAW8.md) and [nine](DRAW9.md) |
| 4 | 10 through 12 | [Overlap bounds](DRAW10.md) |
| 4 | 13 through 99 | [Three scalar tests](DRAW13.md) |
| 3 and 4 | Every $k\ge100$ | [Simultaneous comparison](TAIL.md) |

For **three omitted**, put $a_k=4(3/4)^k-6(1/2)^k+4(1/4)^k$ and $t=k-1$. The maximum is $1-h^t$, where $h/(1-h)=a_k^{1/t}$. For every $k\ge4$, all maximizing laws are the family members at this $h$. At $k=3$, the mass on $A$ is $1/2$ and the other half may be divided arbitrarily over the four complementary triples. This agrees with the two-draw description in [Theorem 3.1](https://arxiv.org/pdf/2611.38970v1#page=7).

For **three drawn**, take $x=h/(1-h)$ to be the unique positive solution of $3[(x+1/4)^t-x^t]=1-4^{-t}$. The maximizing laws are exactly those in the family with this parameter. Their failure probability is
$$
 (1-h)^k+4\big(h+(1-h)/4\big)^k-3h^k-4\big((1-h)/4\big)^k.
$$
In particular $h=1/3$ at $k=3$.

For three collected coupons, [TrureTuring #39299](https://github.com/the-omega-institute/trureturing/pull/39299) already gave the sharp three-draw bound and all equality cases.

## Can one choice of $h$ match or improve on a given law at every deadline?

**For three omitted, no.** [TrureTuring #47399](https://github.com/the-omega-institute/trureturing/pull/47399) previously gave an eight-atom counterexample at draws 3 and 400. The [original argument](https://github.com/the-omega-institute/trureturing/issues/47384) also allows unequal complementary probabilities. A [follow-up](https://github.com/the-omega-institute/trureturing/issues/47384#issuecomment-8087847222) gives an example at draws 3 and 323. Our [variant](WITNESS.md) uses the same support with different weights at draws 3 and 380.

**For three drawn, yes.** The [simultaneous comparison theorem](COMMON.md) gives a single $h\in[1/3,3/7]$ for each input law. Unless the input already has the proposed form with its parameter in this interval, the new law strictly improves the chance of completion at every $k\ge3$. The proof gives an explicit choice of $h$ and characterizes the undominated laws. For i.i.d. laws invariant under permutations within each block of a fixed $3+4$ partition, [TrureTuring #47389](https://github.com/the-omega-institute/trureturing/issues/47389) proved simultaneous comparison with $h=\mathbb E[|X\cap A|]/3$, where $A$ is the three-point block and $X$ is one draw. Its proof also treats prescribed intersection sizes using a separate replacement probability for each draw.

In either model, for each input law there is **one** member of the proposed family with at least as high a completion probability for every $k\ge100$ simultaneously. For the [two-pair class](PAIRS.md) this holds at every horizon. The [large-horizon proof](TAIL.md) also gives the optimal failure probability
$$
 \left(\frac7{3^{3/7}}+o(1)\right)\left(\frac b7\right)^k.
$$

## Verification

[SevenAnswer.lean](../../lean/SevenAnswer.lean) proves both three-draw optima for arbitrary real probability laws, including the equality characterizations and attainment. The principal statements are `SevenCoupons.three_draws` and `SevenCoupons.attained`. The probability is the finite sum of the event indicator times the three independent draw weights.

[SevenWitness.lean](../../lean/SevenWitness.lean) proves the obstruction for three omissions at draws 3 and 380, using exact failure probabilities at draw 3 and bounds at draw 380. Both comparisons are formalized. The main statements are `SevenCoupons.fan_obstruction` and `SevenCoupons.no_common_law`.

[SevenExpectation.lean](../../lean/SevenExpectation.lean) proves the unrestricted minimum mean and every equality case for three omissions. The theorem `SevenCoupons.minimum_expectation` sums the failure probabilities in the extended nonnegative reals. See [the finite comparison proof](EXPECTATION.md).

The remaining conclusions use written arguments. The finite certificates are part of those proofs where indicated. Run the [checks](verify.py) with Python 3.10 or later using only the standard library.

```sh
python3 -IB verify.py
```

The checks use exact integer and rational arithmetic for decisions. They include verification of polynomial signs in algebraic number fields, generation of incidence patterns up to relabeling, positivity of the required matrices, and interval bounds with outward rounding. Decimal values in the text are for reference.
