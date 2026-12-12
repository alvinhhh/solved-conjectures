# Do degree and type determine a representation of a code loop?

[Catalogue](../../README.md) · [Proof](PROOF.md) · [Lean](../../lean/CodeLoopTypes.lean) · [Exact check](verify.py)

**✅ Fully Lean verified · Unrefereed · 11 December 2026**

**No.** Two rank-four, doubly even binary codes of length 23 represent the same nonassociative loop of order 32. Their coordinate classes have sizes $1,1,1,1,1,2,2,2,2,5,5$. One code has a word of weight four. The other has none, so no permutation of coordinates identifies them.

The construction replaces four copies of each of two generator columns. It preserves all codeword weights modulo eight and changes the weight distribution. A single explicit factor set gives the same signed multiplication for both codes.

## Priority correction · 11 December 2026

We withdraw the claim of a new resolution. Our [initial entry](https://github.com/alvinhhh/solved-conjectures/blob/0e8c9693e17d57d07b38ebd5cccfb9aa0ce7619d/results/code-loop-types/README.md) missed [MathDB 343790 in mjkang-estrella/math](https://github.com/mjkang-estrella/math/commit/cc90695e0b90a3abdd89f91584d3b2ce8f4aeafd), which has a Git date of 19 November 2026. That proof gives two reduced rank-seven codes of length 50 representing the same nonassociative loop, each with fifteen coordinate classes of size one and seven of size five. Only one code contains a word of weight eight. This already refutes the printed conjecture. The commit date does not establish the date of first public availability.

Our example below has rank four and length 23. We retain it as a separately verified construction. We do not count it as a new resolution or claim a smallest example.

## Question and prior work

- Grichkov and Pires, [*Code loops: automorphisms and representations*](https://arxiv.org/abs/1412.2185), [Conjecture 2, p. 35](https://arxiv.org/pdf/1412.2185v1#page=35), 2014.
- Pires, Grishkov and Rasskazova, [*Representations of code loops by binary codes*](https://arxiv.org/abs/1909.05143), [Conjecture 1, p. 15](https://arxiv.org/pdf/1909.05143v1#page=15), 2019. The [definitions on pp. 4–5](https://arxiv.org/pdf/1909.05143v1#page=4) specify coordinate permutations and the sorted sizes of the classes of coordinates that agree on every codeword.

Both statements concern representations of a fixed code loop. The examples are reduced, so every class size is below eight. Neither conjecture imposes minimum degree. The question restricted to minimum-degree representations remains separate. The authors’ [2026 revision](https://arxiv.org/abs/2601.02332) omits the numbered conjecture. Its [remark after Corollary 4.4](https://arxiv.org/pdf/2601.02332v1#page=25) asks about identifying the loop itself from type.

On 11 December 2026 (Pacific time), searches by preprint number, authors, conjecture wording, reduced representations and type included arXiv, OpenAlex forward citations, Crossref, DataCite, GitHub code, [MathDB 329414](https://mathdb.com/p/329414/degree-and-type-conjecture-for-representations-of-code-loops), Portuguese-language literature and the [reference catalogue](https://github.com/1337isnot1337/solved-conjectures/blob/080f6dbb8651f7b48dcdc600b2a7ac0d657a94d5/CONTENTS.md). A subsequent search of commit messages led to the counterexample cited in the correction. Citation indexes have incomplete coverage, particularly of revisions and recent results.

## Verification

[CodeLoopTypes.counterexample](../../lean/CodeLoopTypes.lean) proves the two additive encodings are injective, doubly even, reduced and inequivalent. It proves equality of type by matching the coordinate partitions, a stronger witness than agreement of sorted class sizes. It also checks the common factor identities, both division laws, a Moufang identity and nonassociativity. Four-bit messages identify the words in each image, and the signed product uses these same messages. Lean 4.35.0 uses only `propext` and `Quot.sound` for the final theorem.

Run from the repository root with [the pinned Lean environment](../../lean/README.md) and Python 3.10 or later.

```sh
(cd lean && lake env python3 -B check.py CodeLoopTypes)
python3 -B results/code-loop-types/verify.py
```

The Python check reconstructs the words from the columns and tests every ordered triple of messages in each code. AI systems constructed the examples, wrote the proof and formalization, and independently checked the result.
