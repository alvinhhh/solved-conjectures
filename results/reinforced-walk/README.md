# A Gaussian limit for an unbalanced step-reinforced walk

[Catalogue](../../README.md) · [Proof](PROOF.md) · [Lean theorem](../../lean/ElephantFinal.lean)

**✅ Fully Lean verified · Unrefereed · 11 December 2026**

**The non-Gaussianity conjecture is false.** For every $a$ sufficiently close to 1 from below, take $\alpha=1$ and $p=(1+a)/2$. There is an iid sequence of symmetric real innovations with

$$
 \mathbb E\xi_1=0,\qquad
 \operatorname{Var}(\xi_1)=\frac{(2a-1)\Gamma(1+2a)}{2a}>0
$$

for which the almost sure limit in Theorem 3(iii) has the standard normal law. Both copying and sign reversal have positive probability. The innovation distribution can depend on $a$.

## The question

Aguech, Ben Hariz, El Machkouri and Faouzi, [*On a class of unbalanced step-reinforced random walks*](https://doi.org/10.1016/j.spa.2026.105026), pose the conjecture in [Remark 2, p. 4](https://arxiv.org/pdf/2504.14767v4#page=4). We use the hypotheses and notation of [version 4](https://arxiv.org/abs/2504.14767v4). Earlier versions included a non-Gaussian assertion in the theorem itself.

The walk starts with $X_1=\xi_1$. At time $n+1$ it copies a uniformly chosen earlier step with probability $\alpha p$, negates that step with probability $\alpha(1-p)$, and otherwise uses a new innovation. Write $T_n=\sum_{j=1}^n X_j$, $\mu_1=\mathbb E\xi_1$ and $a=(2p-1)\alpha$. In the regime $1/2<a<1$, the question is whether finite, positive innovation variance forces the almost sure limit

$$
 L=\lim_{n\to\infty} n^{1-a}
 \left(\frac{T_n}{n}-\frac{(1-\alpha)\mu_1}{1-a}\right)
$$

to be non-Gaussian.

[Equation (1.1), p. 3](https://arxiv.org/pdf/2504.14767v4#page=3) permits $\alpha=1$. The example uses that endpoint with $p<1$. All the innovations exist, and only the first is used. As the uniform parent ranges grow with time, we take fresh independent draws uniform on their respective ranges. This is the sampling rule in (1.1). Conditioning uses the history before the new draw.

**Scope.** The construction leaves the case $0<\alpha<1$ open. It gives neither an optimal threshold in $a$ nor a single innovation law for an entire interval. It does not assert Gaussianity for the classical unit-step elephant walk.

## Why this works

Let $W$ be the normalized limit of the elephant walk with initial step $+1$. At full reinforcement the limit of interest is $\xi_1 W$, with independent factors. We must find a law for $\xi_1$ that makes this particular product Gaussian.

The proof turns the recurrence for the normalized moments of $W$ into a fixed-point equation for a small signed perturbation of a point mass. Averaging over the line segment joining two points encodes the whole quadratic sum in the recurrence. Removing one slowly decaying exponential permits a convergent convolution series for the reciprocal transform. A mixture of two exponentials then bounds the signed correction pointwise and proves positivity. This yields an actual probability law for the multiplier.

## Prior work

- [Guérin, Laulin and Raschel, Theorem 1.4](https://arxiv.org/pdf/2308.14630v2#page=4) give the elephant limit moments. [Guérin, Laulin, Raschel and Simon](https://arxiv.org/pdf/2409.06836v1) study the normalized moments and their asymptotics. Their [Remark 3.8](https://arxiv.org/pdf/2409.06836v1#page=18) considers a different factorization that would require a positive moment representation. We use a signed interpolation at even indices and establish positivity after division.
- [Pemmasani, Appendix B](https://arxiv.org/pdf/2611.14576v3#page=21) uses exponential randomization and a Mellin transform to study bimodality. That approach suggested studying the transformed moments. The proof here constructs the interpolation directly by real-variable averaging.
- [Portillo del Valle, §2, p. 7](https://arxiv.org/pdf/2510.24881v2#page=7) gives the pathwise initial-amplitude product representation for pure echoing. We use that identity here. Our limit arguments are independent of the asymptotic theorems for echo weights. [Pinelis, Theorem 1](https://arxiv.org/pdf/1803.09838v1) constructs multiplicative factors of a Gaussian using infinite divisibility of its log absolute value. Our problem prescribes one of the factors, the particular elephant limit $W$.
- [Hu and Dong, Theorem 1.1(iii) in v1](https://arxiv.org/pdf/2510.10898v1#page=2), attribute non-Gaussianity to the earlier work of Aguech and coauthors. That preprint predates version 4 of the source. The attribution supplies no separate proof of Remark 2.

Searches before the construction and again on 12 December 2026 UTC covered the paper’s versions, citing and related work, public repositories, mathematical forums and the [reference catalogue](https://github.com/1337isnot1337/solved-conjectures/tree/080f6dbb8651f7b48dcdc600b2a7ac0d657a94d5). Search terms included the title, non-Gaussianity, step reinforcement, echoed steps, elephant limit, multiplicative factors, Gaussian product, Mellin transform and moment division. No earlier resolution or construction of an independent Gaussian multiplier for this limit surfaced. Index coverage is incomplete.

## Verification

[`Elephant.RemarkTwo.counterexamples`](../../lean/ElephantFinal.lean) constructs examples for every exponent in an interval $(a_0,1)$ with $3/4<a_0<1$. `Counterexample.any_limit` identifies any version of the almost sure limit. `remark_two_false` negates the universal assertion already on the fully reinforced subclass.

| Part | Lean source and scope |
| --- | --- |
| Walk | [Transition and moments](../../lean/WalkCore.lean), [probability space and limit](../../lean/ElephantWalk.lean). Independent parent and sign pairs, iid innovations, pathwise coupling and almost sure convergence. Lean numbers the steps from zero. The position at time $n$ still sums $n$ steps. |
| Interpolation | [Averaging](../../lean/ElephantUniform.lean), [integrated bounds](../../lean/ElephantLift.lean), [linear inverse](../../lean/ElephantInverseLinear.lean), [fixed point](../../lean/ElephantFixed.lean), [full recurrence](../../lean/ElephantRealBridge.lean). The formal proof sums successive corrections with summable weighted costs, which gives the moment identities used in the written contraction argument. |
| Division | [Transform inverse](../../lean/ElephantInversion.lean), [gamma law](../../lean/ElephantGamma.lean), [positive density](../../lean/ElephantKernel.lean), [assembly](../../lean/ElephantBridge.lean). The formalization constructs a probability measure and proves transform integrability. |
| Gaussian law | [Moment determinacy](../../lean/ElephantDeterminacy.lean), [product law](../../lean/ElephantProduct.lean), [conclusion](../../lean/ElephantFinal.lean). The final theorem has no moment interpolation or walk-law hypotheses left to supply. |

From the repository root, with [pinned dependencies](../../lean/README.md), run

```sh
(cd lean && lake env python3 -B check.py ElephantFinal)
```

The checker rebuilds 35 modules in Lean 4.35.0 with warnings treated as errors, audits [512 named declarations](../../lean/proofs.json) and replays every module in the kernel. The only axioms used are `propext`, `Classical.choice` and `Quot.sound`. No numerical simulation is used to establish the distribution.

AI systems developed and formalized the argument and performed independent checks.
