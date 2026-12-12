# The largest normalized total run length

[Catalogue](../../README.md) · [Proof](PROOF.md) · [Lean statement](../../lean/RunAnswer.lean) · [Independent checks](verify.py)

**✅ Fully Lean verified · Unrefereed · 12 December 2026 UTC**

## Question and answer

A run is a maximal occurrence of a repetition of length at least twice its least period. Total run length adds the lengths of all these occurrences, including overlaps. Let $\tau(n)$ be its maximum over all words of length $n$.

Amy Glen and Jamie Simpson, [*The total run length of a word* (2013), §5, pp. 9–10](https://arxiv.org/pdf/1301.6568v2#page=9), suspect that $\tau(n)/n^2$ is largest at $n=2$. This is an explicit conjecture in prose. Glen also asks for improved bounds in [Fields Institute Problem 5, pp. 2–3](https://www.fields.utoronto.ca/programs/scientific/12-13/words/OpenProblemList.pdf#page=2).

**Yes.** The maximum is $1/2$, attained only at length two. More precisely, for every nonempty word $w$ of length $n$ over any alphabet,

$$
2\,\operatorname{TRL}(w)\le n^2
$$

with equality exactly when $w$ consists of two equal letters.

The key is to mark a different internal boundary for each run of period at least two. Its distance from the right end limits the charge that the run can place there. Counting overlapping squares pays for the remaining length. This improves the upper bound of [Glen and Simpson, Theorem 8](https://arxiv.org/pdf/1301.6568v2#page=6). The existence of the proposed limit as $n$ tends to infinity and a formula for $\tau(n)$ remain separate questions.

## Prior work

The marking argument uses a suffix order related to the Lyndon-root method in [Bannai et al., §3](https://arxiv.org/pdf/1406.0263#page=3). [Nicaud, §5.2](https://www-igm.univ-mlv.fr/~nicaud/articles/cpm16.pdf#page=8) uses a primitive-square count in an average-case calculation. We prove the required form of the [Three Squares Lemma of Crochemore and Rytter](https://webpages.math.luc.edu/~lauve/papers/wordsbook.pdf#page=148) directly. The proof combines a position-dependent bound with per-period packing and a bound on the number of squares at a common start.

Searches of bibliographic indexes, preprints, public repositories and discussion sites through 12 December 2026 UTC found no earlier general resolution of this maximum question. Coverage was incomplete, including discrepancies between citation counts and retrievable records.

## Verification

[`lean/RunAnswer.lean`](../../lean/RunAnswer.lean) proves `RunLength.sharp_bound` and `RunLength.attained`. [RunBasic.lean](../../lean/RunBasic.lean) defines runs as triples of start, end and least positive period. The sum uses the first $n$ letters of an arbitrary function on the natural numbers. Every finite nonempty word has such an extension. The [proof](PROOF.md) explains why the word-level result implies the statement for $\tau$.

The [pinned setup](../../lean/README.md) checks 49 named declarations across 17 modules in Lean 4.35.0. The axiom audit allows only `propext`, `Classical.choice` and `Quot.sound`. From the repository root run

```sh
python3 -B results/total-run-length/verify.py
cd lean
lake exe cache get
lake env python3 -B check.py RunAnswer
```

The Python checker independently enumerates words up to relabeling through length eight, verifies the finite inequalities, and expands the polynomial identity over the integers. The general proof requires no search over alphabets.

AI systems developed and formalized the proof and independently checked the statement and argument.
