# When does a best binary linear sketch exist?

[Catalogue](../../README.md) · [Exact finite region](FINITE.md) · [Limit and existence](PROOF.md) · [Lean](../../lean/RegionAnswer.lean) · [Exact checks](verify.py)

**✅ Fully Lean verified · Unrefereed · Updated 12 December 2026**

Suppose two parties observe correlated binary vectors and each sends a linear sketch. The goal is to test which of two distinct crossover probabilities generated their observations. A best sketch must be able to simulate every competing linear sketch under both hypotheses with a single channel.

**The exact finite region.** Put $k$ equal to the smaller message budget. For each $n>k$, [the optimality region of truncation](FINITE.md) is exactly the one for $n=k+1$. For distinct correlations of the same sign, complement both noise bits if needed and order the crossover probabilities as $0\le a<b<1/2$. Truncation is best exactly when

$$
g_k(a)\le g_k(b),\qquad g_k(x)=1-x+x\left(\frac{x}{1-x}\right)^k.
$$

For opposite signs, zero correlation, identical parameters or a full input budget, truncation is always best. The formula includes the zero-bit case since $g_0$ is constant.

**The limiting region.** Let $k$ be the smaller bit budget, $n$ the input length and $\rho_i=1-2p_i$ the two correlations. Along every sequence $k\to\infty$ with genuine compression $n>k$, revealing the first $k$ bits is eventually best at a fixed pair exactly when $\rho_0\rho_1\le0$. In the same-sign part of the optimality region the smaller absolute correlation is uniformly bounded by a sharp width asymptotic to $\log(2k)/(2k)$.

**Existence at finite sizes.** When both crossover probabilities lie strictly between zero and one, any greatest linear experiment must be equivalent to truncation. If truncation fails, no third linear sketch can replace it. With a noise parameter equal to 0 or 1 a best sketch always exists, and the proof gives a finite selection rule.

**Key idea.** To simulate a longer sketch, choose a column to delete. One channel simulates the deletion. A second channel simulates its projection modulo the deleted column using one fewer bit. Local bounds on the masses in each pair of projected outcomes let the spare bit restore the column under both hypotheses.

A single extra column can raise the maximum likelihood ratio beyond that of truncation. In the opposite direction, generating Bernoulli noise by activating columns and then thinning the active set shows that any genuinely different sketch misses the *minimum* likelihood ratio of truncation. Together these two obstructions exclude a greatest element.

## Sources and scope

- Adway Girish, Robinson D. H. Cung and Emre Telatar, [*On the Suboptimality of Linear Codes for Binary Distributed Hypothesis Testing*](https://doi.org/10.1109/ISIT62367.2026.11653748), ISIT 2026, [§5, Figure 4 and final sentence, p. 9](https://arxiv.org/pdf/2601.10526v2#page=9). The limiting conjecture leaves the relation between the two dimensions unspecified. The proof gives the compressed growing-rank limit and counterexamples to unrestricted readings. The authors already reported the boundaries for $(1,2)$ and $(2,3)$.
- Robinson D. H. Cung, Adway Girish and Emre Telatar, [*On the Optimality of Truncation Among Binary Linear Sketches*](https://arxiv.org/abs/2611.03979), 2026, [§1.3, printed pp. 3–4](https://arxiv.org/pdf/2611.03979v1#page=4). Their Theorem 1 proves the opposite-sign inclusion, settling the intended two-encoder version of [GCT’s numbered Conjecture 1](https://arxiv.org/pdf/2601.10526v2#page=6). See the [notation clarification](PROOF.md#notation-clarification). Their Proposition 2 allows arbitrary independent masks whose laws may change with the hypothesis. Its two distinct deterministic shifts cannot arise from a fixed linear image of unused Bernoulli bits at two interior parameters, since those input laws have the same support.

The [11 December argument](PROOF.md) treats the limiting and existence questions, proves necessity of the inequality, and gives sufficiency for $n=k+1$ and $k=1$. The [12 December proof](FINITE.md) establishes the missing sufficiency for $k\ge2$ and $n\ge k+2$, answering the first question of §1.3 for every pair of dimensions. We count these together.

**Novelty review, 11 December 2026.** Before the argument and again before release we checked the paper versions and identifiers, author bibliographies, indexed citing papers, arXiv, GitHub, MathOverflow, Math Stack Exchange and the [reference catalogue](https://github.com/1337isnot1337/solved-conjectures/tree/68cd93d755cb0263d3aaec2acce9d6334cb2c87e). Searches combined “Blackwell”, “truncation”, “same-sign”, “binary linear sketches”, “parity”, “coset probabilities” and “undetected error”. [Prior scalar and triangle examples](https://github.com/10m-u/open-problems-catalog/blob/ca8d4d44ba3db527f19f28928c240168f545ecfe/solutions/packet-2026-10-05/bks_research_results.md#L391-L457) concern opposite signs. [Wu’s coset estimates](https://arxiv.org/abs/2608.22837) and [classical code optimization](https://doi.org/10.1109/18.119708) are related. The endpoint objective and character formula are classical. We found no prior resolution of the compressed limit or greatest-element obstruction. Recent and unindexed work could be missing.

A further search on 12 December 2026 checked the versions and citation records of both papers, arXiv, public forums, SCOPE, Resultary and the reference catalogue. We found no earlier proof that every compressed length has the same region. Some citation queries were rate-limited and priority remains provisional.

## Verification and reproduction

The finite theorem covers every pair of parameters in $[0,1]$, including identical hypotheses. The limiting statement is for distinct parameters. The formal experiment has a uniform binary input, independent Bernoulli noise and an ordered pair of full-row-rank linear encoders of arbitrary feasible ranks $a,b\le n$. A single stochastic channel must work under both hypotheses. We use $k=\min(a,b)$.

* [RegionAnswer.lean](../../lean/RegionAnswer.lean) proves the exact criterion for the two equal common prefixes (`SketchRegion.common_prefix_region`), the full message budgets (`distributed_region`) and existence (`distributed_existence`). The [simulation theorem](../../lean/RegionSimulation.lean) builds one kernel for both laws. The corollary `one_extra_iff` compares the regions directly.
* [SketchResults.lean](../../lean/SketchResults.lean), `distributed_limit` and `distributed_convergence`, proves the pointwise limit in Theorem 1 when $k$ grows without bound and $k<n$. For each fixed parameter pair the cutoff works for **all** larger ranks, block lengths and budget splits meeting those conditions. Growth of block length alone does not suffice. The [likelihood obstruction](../../lean/SketchLimit.lean) also includes the uniform exclusion away from zero correlation.
* In the same module, `finite_criterion` and `outside_region` prove Theorem 3 for every feasible split. `endpoint_choice` chooses a collision minimizer over all full-rank column lists, extends its rows in both encoders and proves optimality for either ordering of the hypotheses. These theorems are in `SketchLimit.Budget`.

[Unequal ranks](../../lean/SketchBudget.lean) and the [matrix and column representations](../../lean/SketchMatrix.lean) are part of the proof. The [limit](../../lean/SketchConvergence.lean) includes the known opposite-sign direction. The finite proof handles [interior parameters](../../lean/SketchExistence.lean) and [endpoints](../../lean/SketchEndpoint.lean) separately. The interior argument in Lean uses the increase of translation periods of an averaged test to obtain strictness.

The sharp asymptotic width in §2, the implementation and tie rule for the endpoint search, and the general decision procedure in §4 are written results. The badge does not extend to those refinements.

After [setting up Lean 4.35.0 and the pinned dependencies](../../lean/README.md), run from the repository root.

```sh
(cd lean && lake env python3 -B check.py RegionAnswer)
python3 -B results/binary-linear-sketches/verify.py
python3 -IB results/binary-linear-sketches/check_region.py
```

The first command rebuilds all 32 local modules, checks 134 declarations against the standard axioms `propext`, `Classical.choice` and `Quot.sound`, and replays each module through the kernel.

The second command uses integer and rational arithmetic for 25,846 systematic matrix and parameter combinations, binary channels through row weight 100, and 2,100 two-atom conditions. The third enumerates all 32,501 binary row spaces at lengths one through seven. It compares the output laws at exact likelihood breakpoints for a finite parameter grid, including ties and deterministic endpoints. Each of the 419 exclusions is witnessed by adding a single all-ones column and padding with zeros. These diagnostics are independent of the analytic proofs.

AI systems derived the arguments, formalized the two main resolutions and independently checked their mathematical and formal scope.
