# Logarithmic conversion counts for fixed populations

[Proof](PROOF.md) · [Exact checks](verify.py) · [Lean lemmas](../../lean/PetalBalance.lean)

**🟡 Partial Lean · Unrefereed · 15 December 2026 UTC**

How many indivisible goods must become divisible to eliminate envy if splitting a good reduces its value to a fraction $\alpha$ of its original value? For every fixed number $n\ge2$ of agents with nonnegative additive values, the worst-case minimum is

$$F_n(\alpha)=\Theta_n(1+\log(1/\alpha)),\qquad 0<\alpha\le1.$$

For two agents the leading term is $\log_2(1/\alpha)$ with an error of order at most $\log(2+\log_2(1/\alpha))$. For $n\ge3$ the proof gives the upper bound $n-1+\lceil1024n^4\ln(n/\alpha)\rceil$.

## Source and scope

Rong Luan, Minming Li and Xiaohui Bei ask about the gap in conversion bounds for goods in [*Fair Division with Convertible Resources*, §6, p. 8](https://arxiv.org/pdf/2612.18418v1#page=8). This answers the asymptotic question in the conversion factor with $n$ fixed. The best joint dependence on $n$ and $\alpha$, the exact two-agent count below $\alpha=1/3$, and the separate problem for chores remain outside the claim.

The geometric lower bound comes from [Theorem 10 and Appendix B.4](https://arxiv.org/pdf/2612.18418v1#page=7). The proof uses the authors' [reserve lemma](https://arxiv.org/pdf/2612.18418v1#page=6) at the auxiliary rate one. The actual rate is still $\alpha$. A balanced partition makes each required subsidy smaller than $\alpha$, so one reserve good per agent suffices. The two-agent proof uses subset sums and cut-and-choose. The proof for $n\ge3$ uses [Bucić, He and Lee, Theorem 1](https://arxiv.org/pdf/2610.26686v1#page=2) on families of subsets of a fixed ground set. That result is an external preprint input.

Searches on 15 December 2026 by title, source identifier, conversion bounds and sunflower terminology, including DataCite, Zenodo and public problem collections, found the original question and no earlier matching fixed-population upper bound. The paper is recent and indexing may be incomplete. Priority is unconfirmed.

## Verification

[PetalBalance.lean](../../lean/PetalBalance.lean) proves the arithmetic behind core removal and two-way balancing. Given the support bound it counts exceptional batches. It bounds the change from a mean and proves `PetalBalance.rounding` from balance, agreement on fixed batches and error bounds on the exceptions. It checks the dispersion, subsidy and reserve-share calculations and the final envy comparison.

The subset extraction, external sunflower bound, construction of the balanced shifts, support bound for a vertex, normalization, matching, path subsidies, compactness, lower bound and asymptotic conclusions are in the written proof. The nine named declarations passed a clean Lean 4.35.0 build, import and kernel replay with axioms contained in `propext`, `Classical.choice` and `Quot.sound`.

The [checker](verify.py) constructs rational allocations, including cases with zero values. It tests cyclic shifts by eliminating linear dependencies, rounds the surviving shifts, computes prices and checks the complete envy inequalities. It also tests the geometric obstruction and rejects invalid allocations. The finite examples use supplied small batches and do not test the asymptotic sunflower theorem.

Follow the [pinned setup](../../lean/README.md), then run from the repository root.

```sh
(cd lean && lake env python3 -B check.py PetalBalance)
python3 -B results/convertible-goods/verify.py
```
