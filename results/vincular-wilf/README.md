# A refined Wilf-equivalence for four vincular patterns

[Catalogue](../../README.md) · [Complete proof](PROOF.md) · [Exact checks](verify.py)

**⬜ Written proof without Lean · Unrefereed · 11 December 2026**

## Priority correction · 11 December 2026

We withdraw the claim of a new resolution of the counting conjectures. Our [initial entry](https://github.com/alvinhhh/solved-conjectures/blob/4e313daf190a9f4ef80ac70960dba7c5e4871b45/results/vincular-wilf/README.md) missed a [proof in FlareZ123/sniper](https://github.com/FlareZ123/sniper/commit/c28a317e416d7856b962e6ad658c6cfdd261452a) with a Git date of 3 December 2026. Its equality by record count implies Baxter–Shattuck 22(2) and, with the known pairs, Beaton–Britt 6.1(1). The commit dates do not establish when the files first became public.

The argument below compares different statistics. For example, the [record-preserving bijection](https://github.com/FlareZ123/sniper/blob/83b9edbdf5a55afeb284a5319f9530c9803b8389/problems/semi-baxter-1423/sims/semi_baxter_bijection.py) sends the 2-14-3 avoider 213 to the 14-2-3 avoider 231. Both have two records in their respective directions. For 213 only three ranks can be appended, since rank 3 produces 2143. All four positions in 231 allow a new minimum. Thus that map does not preserve the legal-site statistic. We retain the written argument without counting the equivalence as an original resolution.

## Result

**Answer.** For every $n\ge0$, the same number of permutations of $[n]$ avoid each of **14-2-3**, **2-14-3**, **2-41-3** and **3-2-14**. A dash permits a gap of any length, including zero. Adjacent digits without a dash must be consecutive in position.

For the first class, count places where a new minimum can be inserted. For the second, count ranks that can be appended at the right. Even the distributions of these two counts agree. At size nine, for example, there are 112,657 avoiders in each class and 4,862 in each of the first two classes have all ten sites available.

**Key idea.** In the first class, group the legal insertion sites into blocks separated by right-to-left minima. Splitting a sequence of insertions at the last time it removes every block gives a recurrence for a matrix of generating functions. In the second class, decompose a known family of lattice walks at their last horizontal-axis visit. An identity of formal series turns the walk recurrence into the block recurrence.

## Questions and prior work

This is one missing equivalence appearing in two conjectures.

- Andrew M. Baxter and Mark Shattuck, [*Some Wilf-equivalences for vincular patterns*](https://doi.org/10.4310/JOC.2015.v6.n1.a2), Journal of Combinatorics 6 (2015), p. 43, [Conjecture 22(2)](https://arxiv.org/pdf/1309.7111v2#page=19), ask for the first two classes to have equal size. Their Theorem 20 and reversal link the first and fourth.
- Nicholas Beaton and Nathan Britt, [*23-1-4 avoiding permutations and the powered Catalan numbers*](https://arxiv.org/pdf/2612.16039v1#page=18), 2026, §6.2, Conjecture 6.1(1), ask for all four. Their main theorem treats another pair.
- [Bouvel, Guerrini, Rechnitzer and Rinaldi](https://arxiv.org/pdf/1702.04529v3#page=6), Propositions 3 and 5 and Corollary 6, supply the two-coordinate rules and the known plane/semi-Baxter equality. See also [Kasraoui](https://doi.org/10.1016/j.ejc.2012.07.006), Corollary 1.9(b), and [Borga](https://arxiv.org/pdf/2112.00159#page=31), §5.1.1, for the walk representation.

**Novelty review, 11 December 2026.** Searches before the proof and before release covered the journal and preprint texts, recent arXiv work, author bibliographies, OpenAlex citing records, [OEIS A117106](https://oeis.org/A117106), GitHub, MathOverflow, Math Stack Exchange, HAL, Zenodo and the [reference catalogue](https://github.com/1337isnot1337/solved-conjectures/tree/68cd93d755cb0263d3aaec2acce9d6334cb2c87e). We searched by both conjecture numbers, all four patterns, the corresponding barred forms of 13524 and 21354, “plane permutations” and “semi-Baxter”. A subsequent [commit search by author surnames](https://github.com/search?q=%22Baxter%22+%22Shattuck%22&type=commits) located the earlier-dated proof described above.

## Reproduction

From the repository root with standard Python 3.10 or later, run

```sh
python3 -B results/vincular-wilf/verify.py
```

The script generates every permutation through size nine, compares the stack and walk distributions through size sixteen, and checks the complete rows 0 through 12 of the auxiliary identity through degree 12. It should finish with `Full rows 0..12, degrees 0..12 of Y verified`. None of the finite checks is needed to infer the identity for arbitrary sizes.

AI systems derived and independently checked the argument. No part of the proof is claimed as machine-formalized here.
