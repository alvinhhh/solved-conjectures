# The sharp correlation gap for nonnegative pairwise covariances

**✅ Fully Lean verified · Unrefereed · 26 December 2026 UTC**

[Ramachandra, §5, p. 28](https://arxiv.org/pdf/2609.02659v1#page=28) suggests that the $4/3$ bound might hold if positive correlations are allowed. The suggestion is informal. We interpret the proposed enlargement of pairwise independence as imposing $\Pr(i,j\in S)\ge p_i p_j$ for distinct coordinates with prescribed inclusion probabilities $p_i$.

**The sharp bound is $4/3$.** For any nonnegative increasing set function, let $M$ be its largest expected value over all laws with those marginals and $P$ the largest under the pair constraints. Then $3M\le4P$. This includes the monotone submodular setting of the question. On two coordinates with marginals $1/2$, the indicator of nonemptiness gives $M=1$ and $P=3/4$.

The [proof](PROOF.md) turns any input law into one output law that retains at least three quarters of the expectation **for every such function simultaneously**. The output even makes any two events of the form “all elements of a specified set are present” nonnegatively correlated. Requiring exact pairwise independence is a different problem, where [a five-coordinate example](https://arxiv.org/abs/2606.19663) exceeds $4/3$.

## Formal statements

* [GapOptima.lean](../../lean/GapOptima.lean) proves `PositiveGap.optimum_four_thirds`, the stronger `optimum_gap` and the exact two-coordinate values in `sharp_optima`. The optima are suprema over the finite probability vectors satisfying the stated constraints.
* [CovarianceGapAnswer.lean](../../lean/CovarianceGapAnswer.lean) proves the simultaneous comparison. The retained fraction can be improved to $1-d$ whenever $\max_i p_i(1-p_i)\le d\le1/4$.
* [CovarianceGapSharp.lean](../../lean/CovarianceGapSharp.lean) checks monotonicity, submodularity and the two extremizing laws. See the [Lean instructions](../../lean/README.md) for reproduction.

## Further results in the written proofs

* [Theorem 2](PROOF.md) characterizes equality for the pair constraints and for lower bounds on all joint inclusion probabilities by products of marginals. The note also treats strictly positive covariances on nonconstant pairs using suprema.
* [Equality for pairs of inclusion events](EQUALITY.md) gives the same characterization for monotone submodular objectives. A five-coordinate example separates the equality cases for general increasing objectives.
* [Full association](ASSOCIATION.md) requires nonnegative covariance for **every** pair of increasing functions. The sharp gap in dimension $n\ge2$ then becomes $1/[1-(1-1/n)^n]$, already $27/19$ in dimension three. A single associated output gives a sharp lower bound on the probability of each increasing event in terms of its input probability. The note identifies the earlier submodular and Poisson union results.

These extensions are written arguments. The Lean verification covers the main inequality, the construction and sharpness described above.

## Exact example checks

Run the four standard-library scripts from this directory with Python 3.10 or later.

```sh
set -e
for f in verify.py examples.py equality.py activation.py; do
    python3 -IB "$f"
    python3 -IBO "$f"
done
```

The [coupling checks](verify.py), [examples](examples.py), [equality witness](equality.py) and [activation checks](activation.py) use rational arithmetic. The general bounds follow from the proofs.
