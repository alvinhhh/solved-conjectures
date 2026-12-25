# A geometric counterexample

[Question and sources](README.md) · [All shapes and all probabilities](TAILS.md) · [Lean proof](../../lean/ZengCounterexample.lean) · [Exact checks](verify.py)

## Laws and order

Use the negative binomial parameterization with generating function $((1-q)/(1-qz))^\alpha$, so $N$ counts failures before success when $\alpha=1$. The open question quantifies over all probabilities, so interchanging $q$ and $1-q$ has no effect. The jumps are independent of the count. Each copy of the compound sum has its own independent count and jumps.

Let $Z=1/U$ for $U$ uniform on $(0,1]$. Its upper tail at $s\in\mathbb R$ is $1/\max(1,s)$. It is positive almost surely and has a nontrivial tail probability $1/2$ at 2. The inverted tail at $x>0$ is $\min(x,1)$, both concave and subadditive. Thus the jump law belongs to both $\mathcal H$ and $\mathcal H^*$ of [Zeng, Zou, Su and Hu, Definitions 2.2 and 2.3](https://arxiv.org/pdf/2511.00764v2#page=5).

Take $\alpha=1$, $q=1/10000$ and $p=1-q$. Then $\Pr(N=k)=pq^k$ for $k\ge0$. Write $Y$ for the law of $\sum_{j=1}^{N} Z_j$, with the empty sum zero. For independent copies $Y_1,Y_2$ the comparison from the question requires

$$
\Pr(Y_1>16)\ \le\ \Pr(Y_1+Y_2>32).
$$

Indeed $(1/2,1/2)$ is majorized by $(1,0)$ in (SD), and the same comparison is required by (SD*) for weights $(1/2,1/2)$. We prove the strict opposite.

## Two jumps

Write $T(s)=\Pr(Z_1+Z_2>s)$. For $s\ge2$, condition on the first uniform variable. The second jump exceeds $s-1/u$ with probability one when $u\le 1/(s-1)$. Hence

$$
T(s)=\frac1{s-1}+\int_{1/(s-1)}^1\frac{u}{su-1}\,du
=\frac2s+\frac{2\log(s-1)}{s^2}.
$$

An antiderivative on the second interval is $u/s+\log(su-1)/s^2$.

## Counting zero, one and two jumps

Dropping all higher counts gives the lower bound

$$
\Pr(Y_1>16)\ge pq/16+pq^2 T(16).
$$

For two copies, the probability of $k$ total jumps is $(k+1)p^2q^k$. Their total count is at least three with probability $1-p^2(1+2q+3q^2)=4q^3-3q^4$. Charging this entire probability against the comparison gives

$$
\Pr(Y_1+Y_2>32)\le 2p^2q/32+3p^2q^2T(32)+4q^3-3q^4.
$$

Equivalently, bound the complementary event from below on the first three counts. This is how the Lean proof uses convolution of measures.

Subtracting the bounds and inserting the formula for $T$ yields

$$
pq^2\left[\frac{4\log 15-3\log31}{512}+3qT(32)\right]-4q^3+3q^4 .
$$

Since $\log z\ge1-1/z$ for $z>0$,

$$
4\log 15-3\log31
\ge 1-\frac{31^3}{15^4}=\frac{20834}{50625}>\frac{41}{100}.
$$

The resulting lower bound after dropping $3qT(32)$ is

$$
pq^2\frac{41}{51200}-4q^3+3q^4
=\frac{5129359}{1280000000000000000}>4\cdot10^{-12}.
$$

This proves failure with no numerical logarithm evaluations. The accompanying checker also bounds the two integrals directly by upper and lower rectangles, independently of the antiderivative.

## An explicit continuous example with essential infimum zero

For the stronger support condition in [Chen, Hu, Shneer and Zou, Definition 2 and Remark 5](https://doi.org/10.1017/jpr.2026.10138), change each jump independently to $VZ$ with probability $\varepsilon=10^{-9}$, where $V$ is an independent uniform variable on $(0,1)$. Leave it unchanged otherwise. The new distribution is continuous with essential infimum zero. Its inverted tail is

$$
(1-\varepsilon)\min(x,1)+\varepsilon\int_0^1\min(vx,1)\,dv ,
$$

which is concave. Couple the counts and all unchanged jumps. The probability that any jump changes in one sum is at most $\varepsilon\mathbb EN=\varepsilon q/p$. Hence the difference of the two tail probabilities changes by at most $3\varepsilon q/p<4\cdot10^{-12}$. The strict violation survives. The geometric law is mixed Poisson, since an exponential intensity of mean $q/p$ has Laplace transform $p/(p+qs)$ and therefore gives count generating function $p/(1-qz)$. The [general result](TAILS.md#what-happens-when-the-poisson-intensity-is-random) explains the distinction between a common intensity and independent ones.

## The converse implication

For fixed $\alpha>0$, let $q$ decrease to zero. The negative binomial count has probabilities $1-\alpha q+O(q^2)$ at zero, $\alpha q+O(q^2)$ at one and $O(q^2)$ above one. For a fixed nonnegative weight vector $a$ and any $x>0$, independence gives

$$
\Pr\left(\sum_i a_iY_i>x\right)
=\alpha q\sum_{i:a_i>0}\overline F(x/a_i)+O(q^2).
$$

Thus the necessity argument of [Zeng et al., Theorem 5.1](https://arxiv.org/pdf/2511.00764v2#page=24) carries over. For (SD), compare $(u,v)$ with $((u+v)/2,(u+v)/2)$ and take $x=1$. After division by $\alpha q$ and passage to the limit, $w\mapsto\overline F(1/w)$ is midpoint concave on $(0,\infty)$. Its boundedness gives concavity. For (SD*), compare the sum with $(u+v)Y_1$ to obtain subadditivity. The source assumes a nondegenerate law supported on the nonnegative half-line. Under those standing conditions both necessity statements survive.

The Lean proof covers the standard Pareto geometric witness at the two stated thresholds, including its jump-class hypotheses. The perturbation and converse in this section and the [general tail expansion](TAILS.md) are written results.
