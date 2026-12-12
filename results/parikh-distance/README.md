# Unbounded minimum Hamming distance in four-letter Parikh classes

[Catalogue](../../README.md) · [Proof](PROOF.md) · [Lean theorem](../../lean/ParikhAnswer.lean) · [Exact examples](verify.py)

**✅ Fully Lean verified · Unrefereed · 12 December 2026 UTC**

## Question and answer

Robert Mercaş and Wen Chean Teh ask whether a fixed bound exists for the minimum Hamming distance of any ambiguous Parikh matrix class over any ordered alphabet. See [*Ternary is Still Good for Parikh Matrices*, Question 5.2, p. 14](https://arxiv.org/pdf/2410.15004v1#page=14) and the [journal article](https://doi.org/10.1016/j.tcs.2025.115489). Numbering follows the preprint.

**No.** Fix $a<b<c<d$. For each integer $u\ge1$, the following words form an entire equivalence class.

$$
\begin{aligned}
W &= b\,a\,b^{u+3}c^2\,d\,c^{2u}b^u\,a\,b\,c\,d\,c^2,\\
V &= b^2\,a\,b\,c\,d\,c^u b^{2u}\,a\,b^2c^{u+3}\,d\,c.
\end{aligned}
$$

Their length is $4u+14$. They agree at exactly six positions. The minimum Hamming distance in the class is therefore $4u+8$, which grows without bound on this fixed alphabet.

The key step is to rule out a third member. Label each $b$ by its number of preceding $a$'s and each $c$ by its number of following $d$'s. Four entries of the matrix determine weighted counts of pairs with $c$ before $b$. Equality in a product bound forces the letters in the middle block and then the whole word.

## Context

* [Definition 2.4](https://arxiv.org/pdf/2410.15004v1#page=4) and [Definition 4.2](https://arxiv.org/pdf/2410.15004v1#page=10) use one fixed letter order and take the minimum over all distinct members of the class. The ten counts in the proof are exactly the nonconstant entries by [Theorem 2.2](https://arxiv.org/pdf/2410.15004v1#page=3).
* [Theorem 4.8 and Table 1](https://arxiv.org/pdf/2410.15004v1#page=13) give the ternary possibilities and four-letter examples, including distances 12, 14 and 16. The new point is a family with unbounded minima.
* [Atanasiu, Poovanandran, Abu Zeyneh and Teh](https://doi.org/10.1016/j.ipl.2021.106223) study error correction for Parikh matrices. A class can contain many words and still have small minimum distance.

Targeted literature, citation and public solution repository searches through 12 December 2026 UTC found no earlier resolution. The journal full text was unavailable for comparison, and citation coverage is incomplete.

## Verification

[lean/ParikhAnswer.lean](../../lean/ParikhAnswer.lean) proves `ParikhDistance.two_words` for all $u\ge1$ and `ParikhDistance.unbounded` for every proposed bound. The latter quantifies over all distinct pairs in each witness class. [ParikhBasic](../../lean/ParikhBasic.lean) defines equivalence by the ten scattered-subword counts. Their identification with the matrix entries follows directly by multiplying the four letter matrices, as explained in the proof.

Lean 4.35.0 with the [pinned dependencies](../../lean/lake-manifest.json) checks the proof with only `propext`, `Classical.choice` and `Quot.sound` allowed. From the [Lean directory](../../lean/README.md) run

```sh
lake exe cache get
lake env python3 -B check.py ParikhAnswer
```

From this result directory run

```sh
python3 -IBO verify.py
```

The Python program checks the class reconstruction procedure on every word of length at most six, recovers the full classes for $1\le u\le5$ and checks the formula for 52 parameters. The general theorem uses no finite search.

AI systems constructed the family, formalized the proof and independently checked the argument.
