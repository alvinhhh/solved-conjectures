# Fairness among maximum Nash welfare allocations

[Catalogue](../../README.md) · [Proof](PROOF.md) · [Lean statements](../../lean/MnwTies.lean) · [Exact checks](verify.py)

**🟡 Partial Lean · Unrefereed · 25 December 2026 UTC**

[Lin and Zhou, Section 6, second question](https://arxiv.org/pdf/2612.22455v1#page=7) ask whether choosing among allocations with the same maximum Nash welfare can improve fairness. We address the bivalued submodular setting, where every marginal value is $1$ or $k$ for a real $k>1$. The separate binary setting is outside this result.

**Yes for maximin shares, including the pairwise test.** The following are the best factors uniform over real $k>1$. One allocation attains the entire last column.

| Fairness test | Arbitrary maximum | Chosen maximum |
|---|---|---|
| Pairwise maximin share (PMMS) | $1/2$ | $2/3$ |
| Maximin share (MMS) | $2/5$ | $1/2$ |
| Envy-freeness up to any good (EFX) | $1/2$ | $1/2$ |

For each integer $k\ge2$ the sharp factors are $2k/(3k-1)$ for PMMS and $k/(2k-1)$ for both MMS and EFX. The [proof](PROOF.md#1-statement) also gives the exact PMMS and EFX factors at each noninteger $k$. The PMMS factor has jumps. For example it is $8/11$ at $4$ and $401/601$ at $4.01$.

The selection works by moving goods while preserving the optimum. Sometimes one agent can give away all goods outside a basis of their bundle in return for a single good. The two participants then exchange utilities. To show that the donor still meets the MMS guarantee, the proof uses every possible choice of that single good.

These improvements concern worst cases across $k$. For instance, when $k=2$ PMMS improves from $2/3$ to $4/5$ and MMS from $1/2$ to $2/3$. For noninteger $k<4$ the arbitrary-maximum MMS result already gives at least $1/2$. The upper-bound examples attain the stated PMMS factor exactly and approach the MMS and EFX limits.

The exact MMS factor at noninteger $k$ is left open. The separate question in Section 6 about the existence of exact MMS allocations without requiring maximum Nash welfare is also outside this result.

## Context

* [Lin and Zhou, Theorems 4.2 and 4.4](https://arxiv.org/pdf/2612.22455v1#page=5) give the arbitrary-maximum column and bounds depending on $k$. Their transfer, closure and swap bounds enter the lower bounds here. Rescaling the second valuation and choosing a slightly different bundle size in their Example 4.3 makes the upper bounds apply to **every** maximum.
* [Cousins, Viswanathan and Zick, Proposition 8.1](https://arxiv.org/pdf/2302.03087v3#page=31) already show for integer ratios that no tie rule can always ensure even EF1. Here the precise EFX guarantee is unchanged for all real ratios.
* The wording in [their Example C.1](https://arxiv.org/pdf/2302.03087v3#page=37) might suggest every optimum can be forced close to $2/5$ of the MMS. For the intended capped formula for agent 1 (using minima in place of the displayed maxima), the described optimum permits another tie. Transfer a group-2 good from a recipient of two such goods to agent 1. The two values $2c$ and $c$ switch in the example's notation. Thus the example can show a bad choice of optimum without ruling out a better choice.

Searches of related papers, open-problem lists and public solution collections found no previous resolution of this tie question. Priority remains uncertain.

## Verification

From the repository root, with the [pinned Lean project](../../lean/README.md), run

```sh
(cd lean && lake env python3 -B check.py MnwTies)
python3 -IB results/mnw-ties/verify.py
```

In Lean, `MnwTies.exact_step` and `even_step` prove the integer bound underlying the closed form, using the defining inequalities for the floor. `split_bound` derives inequalities from both rank estimates on a violating part. `tight_pair` forces equality in the transfer bound when the other bundle meets the closure. `exceptional` handles the rank restriction in the five-good case. `deficit` rearranges the donor's product comparison.

The rank model, derivation of the transfer estimates, selection among optima, exchange and averaging arguments, size-vector examples and algorithm are proved in writing. The Python checker independently enumerates short rational periods, optimal size vectors and small tied matroid instances. Its examples give finite checks only.
