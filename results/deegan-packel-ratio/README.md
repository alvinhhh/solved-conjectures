# Deegan–Packel power and voting weight

[Catalogue](../../README.md) · [Proof](PROOF.md) · [Lean theorem](../../lean/PackelReal.lean) · [Ratio](../../lean/PackelBound.lean)

**✅ Fully Lean verified · Unrefereed · 11 December 2026**

The sharp power-to-proportion constant is **2**. For marked voters of total weight $W$ and $m$ other voters of weight one, the marked voters' aggregate Deegan–Packel power satisfies

$$
\rho_A \le \frac{2W}{W+m}.
$$

The bound holds for every positive integer marked weight and every integer quota from 1 through $W+m$. It also allows marked voters of weight one. The ratio requires $W>0$.

In [§5 of their 2021 JAIR paper](https://www.jair.org/index.php/jair/article/download/13136/26720#page=13), Gafni, Lavi and Tennenholtz place the constant between 2 and 3. Their [Lemma E.1](https://arxiv.org/pdf/2108.09216#page=29) already proves the upper bound of 2 when $T<m/2$ and $W<m$, where $T$ is the quota. They ask for tight bounds in [§7](https://arxiv.org/pdf/2108.09216#page=19). The [proof](PROOF.md) pairs each marked subset missing a fixed label with the subset obtained by adding that label. Summing the resulting inequalities gives the matching upper bound for every valid quota. The lower-bound family is the authors' Example 5.1.

## Formal statements

- [`Packel.sharp_real`](../../lean/PackelReal.lean) states the least upper bound in the reals.
- [`Packel.sharp_bound`](../../lean/PackelBound.lean) states the least upper bound in the rationals for the paper's big voters of weight at least two.
- [`Packel.power_le_twice`](../../lean/PackelBound.lean) gives the aggregate inequality, including marked voters of weight one.

The real and rational statements use the same integer voting games. The conclusion concerns the aggregate share of a fixed group. It does not bound how much power that group can lose by splitting.

## Finite checks

[verify.py](verify.py) uses the Python 3.10 standard library or later.

For every partition of marked weight 0 through 8, the script considers 0 through 10 other units, at most 12 voters in total, and every legal quota. It compares direct enumeration of labelled minimal winning coalitions with the grouped formula using exact integers. It checks each subset pair when $m>W$ and checks the aggregate bound in every game.

The run covers 6,770 games, 510,589 minimal winning coalition occurrences and 19,040 subset pairs. It also checks Example 5.1 by the grouped formula for all 127 values from 2 through 128. A mismatch raises an exception even under `python3 -O`.

## Literature scope

On 11 December 2026 (Pacific time), a search of the indexed literature, [citations to the paper](https://api.openalex.org/works?filter=cites:W3203307869), the [reference catalogue](https://github.com/1337isnot1337/solved-conjectures/tree/080f6dbb8651f7b48dcdc600b2a7ac0d657a94d5) and public repository descriptions found no earlier matching bound. That search cannot establish priority.

## Reproduction

All eight Lean modules passed the pinned Lean 4.35.0 build and kernel replay, with 15 named declarations audited. The only axioms reported were propositional extensionality, classical choice and quotient soundness. The real least upper bound ranges over ratios of integer games.

From the repository root, with the [pinned Lean dependencies](../../lean/README.md) installed, run

    (cd lean && lake env python3 -B check.py PackelReal)
    python3 -B results/deegan-packel-ratio/verify.py

AI systems developed and formalized the proof and independently checked the argument against the original question.
