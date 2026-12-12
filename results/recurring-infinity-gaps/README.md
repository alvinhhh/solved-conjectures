# Recurring infinity gaps in compound sequences

[Catalogue](../../README.md) · [Proof](PROOF.md) · [Lean statement](../../lean/NormAnswer.lean) · [Independent checks](verify.py)

**✅ Fully Lean verified · Unrefereed · 11 December 2026**

## Question and answer

Sogol Cyrusian, Alex Domat, Eric Ren and Mayla Ward, [*t-Delta Sets of Numeric Semigroups*](https://vadim.sdsu.edu/reu/2023-3.pdf#page=60), SDSU REU report, 4 August 2023, §3.7, Conjecture 5. A factorization has infinity length equal to its largest multiplicity. The gaps of an element are successive differences between distinct lengths. For a numerical semigroup on a compound sequence, must each gap greater than both $b_1$ and $3$ occur at only finitely many elements?

**Yes.** The gaps occurring at infinitely many elements are exactly $1,\ldots,b_1$. In one direction, multiples of the second generator give adjacent lengths with each prescribed difference. In the other, a fixed exchange involving the first two generators and a balancing argument leave no room for a larger gap at sufficiently large elements.

Use $m$ for the number of replacements and $d$ for the gap. The report uses $q$ for both. The theorem treats them independently. The [formal definition](https://vadim.sdsu.edu/reu/2023-3.pdf#page=57) requires $1<a_i<b_i$, so $b_1\ge3$. The bottom panel of Figure 8 has $a_1=3>b_1=2$ and lies outside this definition. No condition orders the different $b_i$.

## Earlier work

[Kiers, O'Neill and Ponomarenko](https://arxiv.org/abs/1503.05993) give the structure of compound sequences. The 2023 report's [Theorem 3.3.1](https://vadim.sdsu.edu/reu/2023-3.pdf#page=50) already gives a recurring top gap along certain multiples. [Theorem 3.6.3 and Corollary 3.6.4](https://vadim.sdsu.edu/reu/2023-3.pdf#page=58) put $1,\ldots,b_1$ in the union over all elements and settle that union when $b_1$ is largest. The report’s [Lemma 3.2.12](https://vadim.sdsu.edu/reu/2023-3.pdf#page=45) and the later paper’s [Proposition 2.5](https://arxiv.org/pdf/2503.12241#page=6) give certain gaps at every sufficiently large element. In that paper, [Theorems 2.3 and 2.6](https://arxiv.org/pdf/2503.12241#page=4) describe interior arithmetic progressions and eventual periodicity. These results leave open which gaps near the ends of the length sets can recur. Our proof handles the two ends of a length set as well as its interior, without requiring periodicity.

The contribution is an explicit classification by infinite occurrence and a sufficient cutoff. It does not require a description of the full union in Conjecture 4. Literature and public repository searches through 12 December 2026 UTC found no earlier equivalent classification. Citation indexes gave incomplete coverage, including rate-limited requests.

## Verification

[`lean/NormAnswer.lean`](../../lean/NormAnswer.lean) proves `InfinityGap.recurring` for the actual [generator products](../../lean/NormChain.lean) with positive replacement count. Lean uses zero-based indexing, so `b 0` means $b_1$. The theorem gives both an unbounded family of occurrences exactly for the indicated gaps and an explicit finite-set conclusion above $b_1$. [`InfinityGap.eventual`](../../lean/NormUpper.lean) proves the general bound used in the proof. The identification of the products as minimal generators of a numerical semigroup is also explained in writing. The formal statement directly uses all nonnegative factorizations in these products.

The [pinned setup](../../lean/README.md) checks 27 named declarations across nine modules in Lean 4.35.0. The axiom audit permits only `propext`, `Classical.choice` and `Quot.sound`. From the repository root run

```sh
python3 -B results/recurring-infinity-gaps/verify.py
cd lean
lake exe cache get
lake env python3 -B check.py NormAnswer
```

The Python checks compare two methods of enumerating length sets, test the prescribed adjacent witnesses, and exhibit a gap larger than the recurring range. The general conclusion follows from the proof.

AI systems developed and formalized this proof and independently checked its correspondence to the question.
