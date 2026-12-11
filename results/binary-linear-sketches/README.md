# When does a best binary linear sketch exist?

[Catalogue](../../README.md) · [Complete proof](PROOF.md) · [Exact checks](verify.py)

**⬜ Written proof without Lean · Unrefereed · 11 December 2026**

Suppose two parties observe correlated binary vectors and each sends a linear sketch. The goal is to test which of two distinct crossover probabilities generated their observations. A best sketch must be able to simulate every competing linear sketch under both hypotheses with a single channel.

**The limiting region.** Let $k$ be the smaller bit budget, $n$ the input length and $\rho_i=1-2p_i$ the two correlations. Along every sequence $k\to\infty$ with genuine compression $n>k$, revealing the first $k$ bits is eventually best at a fixed pair exactly when $\rho_0\rho_1\le0$. In the same-sign part of the optimality region the smaller absolute correlation is uniformly bounded by a sharp width asymptotic to $\log(2k)/(2k)$.

**Existence at finite sizes.** When both crossover probabilities lie strictly between zero and one, any greatest linear experiment must be equivalent to truncation. If truncation fails, no third linear sketch can replace it. With a deterministic noise law a best sketch always exists, and the proof gives a finite selection rule.

**Key idea.** A single extra column can raise the maximum likelihood ratio beyond that of truncation. In the opposite direction, generating Bernoulli noise by activating columns and then thinning the active set shows that any genuinely different sketch misses the *minimum* likelihood ratio of truncation. Together these two obstructions exclude a greatest element.

## Sources and scope

- Adway Girish, Robinson D. H. Cung and Emre Telatar, [*On the Suboptimality of Linear Codes for Binary Distributed Hypothesis Testing*](https://doi.org/10.1109/ISIT62367.2026.11653748), ISIT 2026, [§5, Figure 4 and final sentence, p. 9](https://arxiv.org/pdf/2601.10526v2#page=9). The limiting conjecture leaves the relation between the two dimensions unspecified. The proof gives the compressed growing-rank limit and counterexamples to unrestricted readings. The authors already reported the boundaries for $(1,2)$ and $(2,3)$.
- Robinson D. H. Cung, Adway Girish and Emre Telatar, [*On the Optimality of Truncation Among Binary Linear Sketches*](https://arxiv.org/abs/2611.03979), 2026, [§1.3, printed pp. 3–4](https://arxiv.org/pdf/2611.03979v1#page=4). Their Theorem 1 proves the opposite-sign inclusion, settling the earlier numbered Conjecture 1. Their Proposition 2 allows arbitrary independent masks whose laws may change with the hypothesis. Its two distinct deterministic shifts cannot arise from a fixed linear image of unused Bernoulli bits at two interior parameters, since those input laws have the same support.

The [proof](PROOF.md) answers the limiting and existence questions. It also gives the exact finite boundary for $n=k+1$ and for $k=1$, and a finite decision procedure in general. An analytic description at every other individual length remains open here.

**Novelty review, 11 December 2026.** Before the argument and again before release we checked the paper versions and identifiers, author bibliographies, indexed citing papers, arXiv, GitHub, MathOverflow, Math Stack Exchange and the [reference catalogue](https://github.com/1337isnot1337/solved-conjectures/tree/68cd93d755cb0263d3aaec2acce9d6334cb2c87e). Searches combined “Blackwell”, “truncation”, “same-sign”, “binary linear sketches”, “parity”, “coset probabilities” and “undetected error”. [Prior scalar and triangle examples](https://github.com/10m-u/open-problems-catalog/blob/ca8d4d44ba3db527f19f28928c240168f545ecfe/solutions/packet-2026-10-05/bks_research_results.md#L391-L457) concern opposite signs. [Wu’s coset estimates](https://arxiv.org/abs/2608.22837) and [classical code optimization](https://doi.org/10.1109/18.119708) are related. The endpoint objective and character formula are classical. We found no prior resolution of the compressed limit or greatest-element obstruction. Recent and unindexed work could be missing.

## Reproduction

Run with standard Python 3.10 or later from the repository root.

```sh
python3 -B results/binary-linear-sketches/verify.py
```

The checker uses integer and rational arithmetic for 25,846 systematic matrix and parameter combinations, binary channels through row weight 100, and 2,100 two-atom conditions. These diagnostics are independent of the analytic proofs.

AI systems derived and independently checked the argument. No part of the proof is claimed as machine-formalized here.
