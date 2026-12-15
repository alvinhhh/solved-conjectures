# All infinity gaps of a compound sequence form an interval

[Catalogue](../../README.md) · [Proof](PROOF.md) · [Lean statement](../../lean/IntervalAll.lean) · [Examples](verify.py)

**✅ Fully Lean verified · Unrefereed · 12 December 2026 UTC**

## Question and answer

Sogol Cyrusian, Alex Domat, Eric Ren and Mayla Ward, [*t-Delta Sets of Numeric Semigroups*](https://vadim.sdsu.edu/reu/2023-3.pdf#page=60), SDSU REU report, 4 August 2023, §3.7, Conjecture 4. If the minimal generators form a compound sequence, is the set of infinity gaps an interval?

**Yes.** In a factorization of an element $x$, take the largest multiplicity of a generator as the length. The infinity gaps at $x$ are the successive differences of the ordered distinct lengths. For the union over all elements there is a finite integer $D$ such that

$$
\Delta_\infty(S)=\{d\in\mathbb Z:1\le d\le D\}.
$$

With at least two generators, $D\ge b_1$. With one generator, $D=0$ and the set is empty. The union includes gaps seen only finitely often. For example, in $\langle4,6,51\rangle$ the union runs from one through ten, although only one through three recur infinitely often.

The proof reduces a large gap to a smaller element whenever factorizations on opposite sides share a generator. In the remaining case the first prefix exhibiting both sides identifies a single exchange. Adding copies of the smallest generator then makes the gap pass through every required intermediate size.

## What changes for other generating sets?

With three minimal generators the gap set can split into **any prescribed positive number of intervals**, even when the smallest generator is three. For instance, $\langle3,26,37\rangle$ gives $[1,6]$, $[8,11]$, $[14,16]$ and $[20,21]$. The [companion theorem](components/README.md) gives the complete sets in a family, a test for individual large gaps and the [Lean proof](../../lean/TripleAnswer.lean). This addresses the classification direction on p. 61. The general classification of three-generator sets remains open.

## Sources and prior work

Use the [definition on pp. 57–58](https://vadim.sdsu.edu/reu/2023-3.pdf#page=57), including $1<a_i<b_i$ and triangular coprimality. The different $b_i$ need not be ordered. The bottom example in Figure 8 has a reversed first inequality and falls outside the stated definition.

[Kiers, O'Neill and Ponomarenko](https://arxiv.org/abs/1503.05993) develop the structure of compound sequences. The report's [Theorem 3.6.3 and Corollary 3.6.4](https://vadim.sdsu.edu/reu/2023-3.pdf#page=58) give the initial interval and the full answer when $b_1$ dominates. Corollary 3.6.11 on the next page bounds the largest gap in the other case. [Cyrusian et al.](https://arxiv.org/abs/2503.12241) ([author copy](https://vadim.sdsu.edu/cdoprw.pdf)) prove periodicity and results for special families. The additional step here is to fill the interval through the largest exceptional gap in every admissible compound sequence. The [recurring-gap result](https://github.com/alvinhhh/solved-conjectures/blob/5402fd415a06099cd5f4c422836c42c588fc6901/results/recurring-infinity-gaps/PROOF.md) supplies a cutoff for finding such gaps.

Searches through 12 December 2026 UTC found no previous resolution of the general interval assertion. Citation indexes and repository searches have incomplete coverage.

## Verification

[`lean/IntervalAll.lean`](../../lean/IntervalAll.lean) proves `InfinityGap.global_interval`. [IntervalAnswer](../../lean/IntervalAnswer.lean) proves downward closure and the nontrivial case. [IntervalBridge](../../lean/IntervalBridge.lean) identifies the finite-prefix formulation with the factorization lengths used in [NormBasic](../../lean/NormBasic.lean). Lean uses zero-based indices, with `b 0` denoting $b_1$. The formal theorems use all nonnegative factorizations in the specified products. The proof also explains why these products form the minimal generators of a numerical semigroup.

The [pinned setup](../../lean/README.md) uses Lean 4.35.0. The check covers 27 modules and 66 named declarations, including the nine modules shared with the recurring-gap theorem. The axiom audit allows only `propext`, `Classical.choice` and `Quot.sound`. From the repository root run

```sh
python3 -B results/compound-infinity-interval/verify.py
cd lean
lake exe cache get
lake env python3 -B check.py IntervalAll
```

The independent Python checker illustrates the descent and exchange arguments on six sequences. It uses a separate elementary cutoff to check the full example $\langle4,6,51\rangle$. The other five computations describe finite ranges.

AI systems derived and formalized the argument and independently checked it against the source.
