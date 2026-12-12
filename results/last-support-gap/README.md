# A larger gap at the last occurrence of three

[Catalogue](../../README.md) · [Proof](PROOF.md) · [Lean statement](../../lean/LastAnswer.lean) · [Independent checks](verify.py)

**✅ Fully Lean verified · Unrefereed · 12 December 2026 UTC**

## Question and answer

Sogol Cyrusian, Alex Domat, Eric Ren and Mayla Ward, [*t-Delta Sets of Numeric Semigroups*](https://vadim.sdsu.edu/reu/2023-3.pdf#page=30), SDSU REU report, 4 August 2023, §2.7, Conjecture 1.

For an element $x$ of a numerical semigroup $S$, let $L_0(x)$ be the set of numbers of distinct minimal generators used in its factorizations. Let $\Delta_0(x)$ consist of the differences between consecutive entries in the increasing list of $L_0(x)$. If $x$ is the last element at which $i$ belongs to $\Delta_0(x)$, must $i$ be the largest member of $\Delta_0(x)$?

**No.** Take

$$
S=\langle 128,192,224,264,272,290,324,847\rangle.
$$

The last occurrence of $3$ is at $2541$. There $L_0(2541)=\{1,5,8\}$, giving $\Delta_0(2541)=\{3,4\}$. The largest gap is four.

The [report's Theorem 2.1.4](https://vadim.sdsu.edu/reu/2023-3.pdf#page=6) gives eventual gaps $\{1\}$ in this setting. In particular, the printed last-occurrence expression requires care for $i=1$. The example uses a gap greater than one and proves that its last occurrence exists.

## Prior work

The [report's §2.6](https://vadim.sdsu.edu/reu/2023-3.pdf#page=27) constructs semigroups whose union of support gaps has missing values. [Cyrusian et al.](https://arxiv.org/abs/2503.12241) study which sets can occur as such unions. Here the issue is the order of the final occurrences and which gaps coexist in one element. Searches through 12 December 2026 UTC found no earlier resolution of this particular assertion. Indexing of the report and coverage of citations were incomplete.

## Verification

[`lean/LastAnswer.lean`](../../lean/LastAnswer.lean) proves `LastGap.counterexample`. The proof checks numerical semigroup closure and cofiniteness, minimality, the exact support sizes at $2541$, both gaps there and absence of gap three at all larger natural numbers. It derives the bit calculations from lists of nonnegative coefficients and evaluates the finite certificates by kernel reduction.

The [pinned setup](../../lean/README.md) checks 28 named declarations across eight modules in Lean 4.35.0. It allows only `propext`, `Classical.choice` and `Quot.sound` in the axiom audit. From the repository root run

```sh
python3 -B results/last-support-gap/verify.py
cd lean
lake exe cache get
lake env python3 -B check.py LastAnswer
```

The checker enumerates the factorizations at $2541$ directly. It also computes two independent tables of support sizes, one by adding generators and one by shortest paths for all 255 nonempty supports. They agree on all 8,324 values checked, both with and without the requirement that $128$ occur.

AI systems developed the counterexample and its proof, formalized the argument and checked the result independently.
