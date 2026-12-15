# The sharp offline comparison on a cycle

**🟡 Partial Lean · Unrefereed · 15 December 2026 UTC**

[Proof](PROOF.md) · [Original question, p. 15](https://arxiv.org/pdf/2610.15776v1#page=15) · [Finite formula](../../lean/CircleLattice.lean) · [Exact tests](verify.py)

Md. Tanzeem Rahat, Md. Rawha Siddiqi Riad and Md. Manzurul Hasan, *Exact and Asymptotic Analysis of Greedy Online Facility Assignment on Cycle Metrics* (2026), §11.1, question 2, ask for the leading constant of the expected offline optimum $O_n$ for $n$ iid uniform requests on the circle of circumference $n$ with one facility at each integer.

**The limit is $(\pi/2-1)/\sqrt{2\pi}=0.2277147882\ldots$.** In the authors' notation,
$$
 \lim_{n\to\infty}O_n/n^{3/2}=\frac{\pi/2-1}{\sqrt{2\pi}},
 \qquad
 \lim_{n\to\infty}G_n/O_n=\frac{\pi}{2\pi-4}.
$$
The second limit uses their greedy Theorem 10. Question 1 about the optimal online rule is separate.

Round requests to the grid. Sorting the heights of a walk with multinomial increments turns the optimized transport cost into a weighted sum of gaps. Each expected gap is a single binomial probability. This gives an exact finite sum for the **rounded** problem and a continuous-model remainder of order at most $\sqrt{n\log n}$.

## Prior work

[Hundrieser, Klatt and Munk, Theorem 3.1](https://arxiv.org/pdf/2103.15426) already give a distributional limit for circular empirical transport against the population. For the unit circle, replacing the uniform population with the uniform grid costs at most $1/(4n)$ in transport distance. The expected limit also follows by uniform integrability, since the squared distance to the population is bounded by the integral of the squared empirical CDF error, of expectation $1/(6n)$. We focus on evaluating the constant, the exact lattice sum and the error estimate.

[Caracciolo and Sicuro, (25)](https://arxiv.org/pdf/1406.7565) study periodic assignment with a grid for power costs $p>1$. [Liang, Wang and Xu](https://papers.ssrn.com/sol3/papers.cfm?abstract_id=5360747) consider two random samples. The gap formula uses the classical walk order-statistic identities as given in [Pitman and Tang, (3.7)–(3.8)](https://www.columbia.edu/~wt2319/Extreme%20order.pdf#page=9). A bounded search found no earlier explicit answer to question 2. Priority remains unconfirmed.

## Verification

[CircleMedian](../../lean/CircleMedian.lean) proves absolute-deviation minimization for sorted heights and its gap formula. [CircleBinomial](../../lean/CircleBinomial.lean) evaluates the positive-part sum. [CircleLattice](../../lean/CircleLattice.lean) proves `CircularCost.lattice_formula` for a finite weighted law given sorted heights and the walk mean identity, and `assignment_stability` for arbitrary pairs of optimal permutations. The probabilistic identities, cycle flow interpretation, rounding models, asymptotics and remainder are written proofs.

The checker solves assignments by dynamic programming over all remaining destinations for every request multiset through order eight. It weights by the exact number of labelled lists, checks each mean gap and compares with the finite sum. It also checks a grid of thirds through order five and permutation averages including ties.

From the repository root with the [pinned setup](../../lean/README.md), run

```sh
python3 -IB results/cycle-offline/verify.py
cd lean
lake exe cache get
lake env python3 -B check.py CircleLattice
```
