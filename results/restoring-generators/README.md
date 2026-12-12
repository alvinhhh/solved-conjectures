# Restoring one generator can change the system of length sets

[Catalogue](../../README.md) · [Complete proof](PROOF.md) · [Exact checks](verify.py)

**✅ Fully Lean verified · Unrefereed · 11 December 2026**

**Answer.** No. The deletions preserving the full system of sets of factorization lengths need not be closed under taking subsets.

Start with the consecutive integers 22 through 36 as generators. Keeping just $22,23,24,33,35,36$ preserves the entire system. Restoring 34 then destroys the singleton $\{4\}$. The obstruction is easy to see at 100.

$$
100=33+23+22+22=33+33+34.
$$

Before restoration this was the **only** element admitting length four and no other length. The [proof](PROOF.md) establishes that uniqueness and deals with all larger integers by induction. It gives two infinite counterexample families. The first loses a length set, and the second gains one absent from the full system.

## Question and novelty

Sung Hyup Lee, Christopher O’Neill and Brandon Van Over, [*On arithmetical numerical monoids with some generators omitted*](https://doi.org/10.1007/s00233-018-9952-3), Semigroup Forum 98 (2019), 315–326. See [Problem 3.4, preprint p. 4](https://arxiv.org/pdf/1712.06741#page=4) with the hypotheses in [Notation 3.1, p. 3](https://arxiv.org/pdf/1712.06741#page=3). The implication at the end of Problem 3.4 specifies subset closure for the family of omissions that preserve the system. The paper reports affirmative computational evidence.

**Novelty review, 11 December 2026.** Searches before the proof and again before release included the arXiv version, publication metadata, authors’ pages, citation records, GitHub, MathOverflow, Math Stack Exchange, Zenodo and the [reference catalogue](https://github.com/1337isnot1337/solved-conjectures/tree/68cd93d755cb0263d3aaec2acce9d6334cb2c87e). We searched by title, DOI, problem number, “subset-closed”, “simplicial complex”, “generator deletion” and “systems of sets of lengths”. [Hashuga, Herbine and Jensen](https://arxiv.org/abs/2009.01981) study quadratic sequences. [Moskowitz and O’Neill, Remark 4.10](https://arxiv.org/pdf/2311.05786#page=11) discuss agreement for large elements. It is a small length set that disappears here. We found no prior counterexample. The comparison used the accessible preprint and publisher records. Unindexed material may be missing.

## What Lean proves

[`Omissions.admissible_failure`](../../lean/Omissions.lean) exhibits a strict pair of omission sets with all arithmetic hypotheses, numerical-monoid properties and exact atom sets. `counts` proves equivalence of repeated sums with coefficient-vector factorizations at each length. `unique_four` identifies 100 as the sole witness of $\{4\}$ in the six-generator monoid. `same_system` and `restored_system` prove the system equalities over all natural numbers. `problem_3_4` refutes subset closure.

The ✅ label covers this negative answer. The two infinite families in [§§1–2](PROOF.md) are written strengthenings. Their generality lies outside the Lean proof.

**Statement correction, 11 December 2026.** The [first version](https://github.com/alvinhhh/solved-conjectures/blob/8c9c22cf35a6a3668c8cb4b5285f294916911154/results/restoring-generators/PROOF.md) gave the broader width condition $0<w<a$. The cited section assumes $4\le w<a$. The concrete witness and both families satisfy the latter condition.

## Reproduction

The [Lean 4.35.0 project](../../lean/README.md) pins all dependencies. The checked declarations use only `propext`, `Classical.choice` and `Quot.sound`. After installing the pinned dependencies, run from the repository root with Python 3.10 or later.

```sh
(cd lean && lake env python3 -B check.py Omissions)
python3 -B results/restoring-generators/verify.py
```

The independent checker represents the support of each length by a bit set. It tests all 4,094 choices in the first family for $1\le t\le11$, and every odd $d$ from 3 through 65 in the second. For the latter, the counters in the printed output report how many length sets disappear and how many new ones appear after restoration in the finite check. The argument in the proof gives the common tail in each family. No finite computation is essential.

AI systems derived both families, formalized the counterexample and performed independent checks.
