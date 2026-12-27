# Which hypergeometric law has the smallest upper tail at its mean?

**🟢 Partial Lean with computer-assisted proof · Unrefereed · 27 December 2026 UTC**

Fix the population size $n$ and a sample size $1\le k<n$. If $X_i$ counts marked elements in a uniform sample without replacement from a population with $i$ marks, minimize $\Pr(X_i\ge ik/n)$ over $1\le i<n$.

**For every finite $(n,k)$, compare at most two explicit expressions of degree at most five.** The [table](PROOF.md) gives the minimum, and the [optimizer rule](OPTIMIZERS.md) gives all the marked counts attaining it. At half sampling every odd count wins. At $(n,k)=(10,4)$ the choices are 3 and 8. Away from half sampling, each open band has at most one tie as the population grows at fixed reduced sample size.

[Csóka](https://arxiv.org/pdf/1505.06984v1#page=4) proposed exceptional class sizes 1, 2, 3 and 5. [Premkrishna's 25 December preprint, Theorem 1.2](https://github.com/ShrishPremkrishna/ahlswede-khachatrian-large-k/blob/07e37b25e39eb4a72011a015e19e1dc749c1d6ef/paper/ak.tex#L73-L114) gives the same intermediate table for the broader problem of nonnegative subset sums for all sufficiently large sample sizes. Its [final section](https://github.com/ShrishPremkrishna/ahlswede-khachatrian-large-k/blob/07e37b25e39eb4a72011a015e19e1dc749c1d6ef/paper/ak.tex#L646-L655) leaves the cutoff unspecified. In particular, the two branches using five exceptional elements, their necessity for arbitrarily large populations and the isolated case $k/n=2/5$ already follow in that range.

Here the proof covers **every sample size in the two-valued problem**. It determines the exact finite switches, including the first sample sizes at which each candidate can win strictly. The [comparison with the earlier theorem](REFERENCES.md#the-sufficiently-large-sample-theorem) explains the implication and its limits. [Kim, Kim and Kim, Theorem 1](https://www.sciencedirect.com/science/article/abs/pii/S0167715226004281) cover $n\ge4k$, and [Liu, Theorem 1.1](https://arxiv.org/pdf/2612.40513v1#page=6) gives the star bound for $3n>10k$. Both have reflected consequences.

[Ai and Pelekis](https://arxiv.org/pdf/2601.09485v2#page=1) ask for the sharp probability. [Ai, Kuželka and Pelekis](https://arxiv.org/pdf/2606.30486#page=3) spell out the optimization. The [earlier lower-tail question](https://math.stackexchange.com/q/5054861) is equivalent by complementing the marked set. The calculation also evaluates the candidate minimum in [MathOverflow 490781, equation (2)](https://mathoverflow.net/q/490781). The equality proposed there for unrestricted lists remains a separate question.

## What Lean checks

[HyperBands.lean](../../lean/HyperBands.lean) proves `HyperMean.lower_band` and `HyperMean.upper_band`. Each theorem accepts the affine endpoint bounds, a cutoff $j\le\min(i,k)$ and finitely many positive forward differences. It then proves a strict inequality for the actual sample-count CDF or its complement throughout the specified range. The supporting files prove [the count identity](../../lean/HyperCounts.lean), [real-parameter monotonicity](../../lean/HyperMonotone.lean) and [the polynomial degree and Newton argument](../../lean/HyperNewton.lean) from [falling factorials](../../lean/HyperBase.lean).

For $q=A/d$ the Lean affine coefficients are $a=A/d$, $b=-e/d$ for a lower tail and $b=e/d$ for an upper tail. The integer checker multiplies the corresponding unnormalized gap by $\operatorname{den}(c)d^i>0$, preserving every difference sign. The upper-tail cutoff is $\lceil ik/n\rceil-1$, so its complement includes a possible atom at the mean.

The finite sign calculations, band coverage, outside analytic bounds, overall minimization and corollaries are supplied by the written proof and exact scripts. The [Lean instructions](../../lean/README.md) cover the conditional theorems.

## Reproduction

From this directory use Python 3.10 or later with the standard library.

```sh
set -e
for f in verify.py independent.py examples.py switch.py; do
    python3 -IB "$f"
    python3 -IBO "$f"
done
```

[verify.py](verify.py) treats 402 small pairs and verifies 53,710 positive Newton coefficients across 1,482 polynomials. [independent.py](independent.py) constructs the polynomials by Newton-basis multiplication and checks the same counts of positive coefficients. [examples.py](examples.py) returns a minimizing size and checks small cases by explicit subset enumeration. [switch.py](switch.py) checks all optimizer sets below population 60, along with the finite signs for the switching rule.
