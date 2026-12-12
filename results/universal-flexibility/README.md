# A commutative universally flexible loop outside the middle Bol class

[Catalogue](../../README.md) · [Proof](PROOF.md) · [Lean construction](../../lean/BKKP.lean) · [Isotopes](../../lean/AllIsotopes.lean) · [Finite check](verify.c)

**✅ Fully Lean verified · Unrefereed · 11 December 2026**

[Problem 7.5](https://euclid.nmu.edu/~jophilli/uflex.pdf#page=13) asks whether a commutative loop can be flexible in every loop isotope and have the antiautomorphic inverse property (AAIP), while failing the middle Bol identity.

**Yes.** The example has 1,024 elements. Its inverse reverses products. In one isotope that law fails at the ordered pair $(1,774)$, giving 27 on one side and 539 on the other. The symbols here are integer labels, with 0 the original identity. We make no minimality claim.

The construction starts from the 32-element example in Table 3 of the paper. In three copies of that loop we link the first binary coordinates and retain only the parity of the three central bits. The errors in the inverse law then cancel. The error in the middle Bol identity survives.

## Question and related work

Riley Britten, Michael Kinyon, Kenneth Kunen and J. D. Phillips, [*Loops with universal and semi-universal flexibility*](https://doi.org/10.4064/bc129-2), Banach Center Publications **129** (2025), 35–49. The [arXiv manuscript](https://arxiv.org/abs/2312.06061v1) and [author manuscript](https://euclid.nmu.edu/~jophilli/uflex.pdf) give both the question in §7 and the isotope and division conventions in §2.

In [Example 5.3](https://euclid.nmu.edu/~jophilli/uflex.pdf#page=8) the commutative loop lacks AAIP, while its other isotope has AAIP and lacks commutativity. The [existing formalization of those examples](https://github.com/google-deepmind/formal-papers-2023/blob/07aeb63067d9f2b6e2e31b0f56f66747f4ec7bfc/arxiv/2312.06061/Papers/arxiv_2312_06061/MiddleBolExamples.lean) is independent of the proof here.

On 11 December 2026 (Pacific time), searches covered the article and its authors, citation records, arXiv, OpenAlex, DataCite, GitHub, public problem lists and the [reference catalogue](https://github.com/1337isnot1337/solved-conjectures/tree/fe3cce1ac8ecd8016a206100f1fb5013b58b3795). Terms included “commutative UF loop”, “middle Bol”, “universally flexible”, “completely flexible”, “universal elasticity” and both spellings of antiautomorphic. We found no earlier resolution of Problem 7.5. Unindexed work and inaccessible full texts limit that conclusion.

## Verification

[BKKP.problem75](../../lean/BKKP.lean) proves the loop and division laws, commutativity, flexibility of every principal isotope, AAIP and the explicit middle Bol failure. The computation of the flexibility law reduces to 256 cases in the Lean kernel. [BKKP.problem75_all](../../lean/AllIsotopes.lean) treats arbitrary isotopies by three bijections and proves failure of universal AAIP directly. Both theorems use only `propext` and `Quot.sound`. The separate `BKKP.ten_bits` proves that the explicit carrier is in bijection with ten bits.

For the direct AAIP failure take the isotope $r\star s=r\cdot D(4,s)$, whose identity is 4. Its right inverse is $J_\star(r)=4\cdot D(r,4)$. In the labels of the proof, $1\star774=3$ and $J_\star(3)=27$, while $J_\star(774)\star J_\star(1)=534\star9=539$.

The [C11 check](verify.c) reconstructs division by inverting rows. It tests every quadruple in the 32-element factor and every ordered pair in the 1,024-element loop, then evaluates both failures. The [proof](PROOF.md) explains why flexibility passes to the large loop.

With the [pinned Lean environment](../../lean/README.md), Python 3 and a C11 compiler, run from the repository root

```sh
(cd lean && lake env python3 -B check.py AllIsotopes)
python3 -B results/universal-flexibility/verify.py
```

AI systems constructed the example, wrote the proof and formalization, and independently checked the argument and the finite calculations.
