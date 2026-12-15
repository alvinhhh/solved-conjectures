# High entropy from a binary Toeplitz matrix

[Catalogue](../../README.md) · [Proof](PROOF.md) · [Lean theorem](../../lean/ToeplitzAnswer.lean) · [Exact checks](verify.py)

**✅ Fully Lean verified · Conjecture 1 · Unrefereed · 15 December 2026 UTC**

## Question and answer

Raphaël Clifford, Markus Jalsenius and Benjamin Sach, [*The complexity of computation in bit streams*, Conjecture 1, p. 16](https://arxiv.org/pdf/1504.00834#page=16) (2015). Can a fixed binary Toeplitz matrix with $h$ rows and $\alpha h\lg h$ columns retain at least $\gamma h\lg h$ bits of entropy on independent, uniform input bits, for absolute constants $0<\alpha,\gamma\le 1$?

**Yes, with $\alpha=1$ and $\gamma=1/12$.** Use base-two logarithms and round the width down to an integer. For every $h\ge1$ a single diagonal sequence specifies the matrix. The only randomness is in the input. Multiplication and addition use ordinary integers.

Write $W=\lfloor h\lg h\rfloor$. Some $K\ge h\lg h/12$ columns have distinct subset sums. Consequently no output can have more than $2^{W-K}$ preimages. The estimate holds even for min-entropy.

**The optimal leading constant is $1/2$.** A [second construction](SHARP.md) achieves at least $h\lg h/2-O(h\sqrt{\lg h})$ bits. It uses cyclic shifts of finite-field trace tests at several densities. The integer outputs separate the layers by powers of two. A polynomial root bound then tells us how many consecutive shifts to keep. The construction is deterministic and runs in time polynomial in $h$. The asymptotic theorem is a written result.

## All-height construction

Each group of columns consists of translates of one polynomial. Multiplying the polynomial by $1+z^{2q}+z^{3q}$ gives the next group, with $q$ increasing by a factor of four each time. Two different inputs giving the same sum would force their first differing group to vanish modulo this factor. Separating exponents by residue modulo $q$ reduces that to a signed sum of even powers of a cubic root. Its largest term is too large to cancel.

## Scope and sources

The matrix proves the premise of [Theorem 1 on p. 4](https://arxiv.org/pdf/1504.00834#page=4). The cell-probe reduction belongs to the authors. Its proof is outside the formalization here. The [MathOverflow question on random partial circulants](https://mathoverflow.net/questions/176987/a-conjecture-about-the-entropy-of-matrix-vector-products) has a different quantifier on the matrix. Existence of this deterministic construction leaves that question open.

The original paper credits the older coin-weighing results for unrestricted matrices. The authors also give a [finite-field rank argument for convolution](https://theoryofcomputing.org/articles/v015a002/v015a002.pdf). The statement here requires a binary matrix constant on diagonals and an integer output with a superlinear number of bits of entropy. Searches through 15 December 2026 by paper, authors, convolution bounds, entropy, detecting matrices and coin weighing, including deposited works and public solution collections, found no earlier matching construction or proof. Coverage is incomplete.

## Formal verification

[ToeplitzAnswer](../../lean/ToeplitzAnswer.lean) proves `ToeplitzBits.conjecture_one` and the explicit bound `fixed_matrix`. The matrix is the function $M_{i,c}=u(i-c)$, with $u$ Boolean. [ToeplitzEntropy](../../lean/ToeplitzEntropy.lean) defines the natural-number response and the average information of its output on the whole Boolean cube. The probability of the output at $x$ is its fiber size divided by $2^W$.

[ToeplitzDigit](../../lean/ToeplitzDigit.lean) and [ToeplitzProject](../../lean/ToeplitzProject.lean) give the signed-base separation and the residue calculation. [ToeplitzFilter](../../lean/ToeplitzFilter.lean) proves the binary coefficient condition and injectivity. [ToeplitzSlot](../../lean/ToeplitzSlot.lean) and [ToeplitzTape](../../lean/ToeplitzTape.lean) place the columns, prove disjointness and recover the selected input bits with the other bits fixed.

The Lean argument takes only full packets of $q$ columns, which already give the claimed constants. The sharper $K>h\lg h/4-7h/12$ in the [proof](PROOF.md) also uses the last incomplete packets and is a written refinement. No numerical tests are needed in either argument.

For the sharp refinement, [ToeplitzSpectrum](../../lean/ToeplitzSpectrum.lean) proves `ToeplitzBits.Layers.spectral_entropy` conditional on the character projections and matrix identities specified in [§7](SHARP.md#7-scope-and-verification). It proves independence of the initial shifts, separation across layers, the fiber bound and entropy lower bound. Deriving these inputs from the field, selecting the filters, estimating their count and proving asymptotic optimality remain written.

Run from the repository root with the [pinned setup](../../lean/README.md).

```sh
python3 -IB results/toeplitz-entropy/verify.py
python3 -IB results/toeplitz-entropy/check_sharp.py
cd lean
lake exe cache get
lake env python3 -B check.py ToeplitzAnswer ToeplitzSpectrum
```

The combined replay covers 11 modules and 78 named declarations. The permitted axioms are `propext`, `Classical.choice` and `Quot.sound`. The finite checker compares 124,690 selected columns with the filters, tests all selected inputs through height 18 and all inputs through height 6, and exhibits a collision if the exponent restriction is dropped.

The [cyclic checker](check_sharp.py) compares conditional weights, character sums, binary elimination and the actual diagonal placement at heights 115, 291, 643 and 1,411. It checks 6,026 retained columns and 196,608 subset sums across the four examples. A separate degree-ten control shows why sufficient binary weight alone does not guarantee a nonzero evaluation.
