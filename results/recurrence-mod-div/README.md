# Recovering a recurrence term by a remainder and a division

[Catalogue](../../README.md) · [Proof](PROOF.md) · [Lean statements](../../lean/ModDivAnswer.lean) · [Original polynomials](../../lean/ModDivOffset.lean) · [Integer checks](verify.py)

**✅ Fully Lean verified · Unrefereed · 11 December 2026**

## Question and answer

M. Prunescu and J. M. Shunia, [*On Modular Representations of C-Recursive Integer Sequences*](https://cs.uwaterloo.ca/journals/JIS/VOL28/Prunescu/prunescu3.pdf#page=7), *Journal of Integer Sequences* 28 (2025), 25.5.3, Open Problem 11, ask whether division followed by reduction modulo a base gives an arithmetic proof of the reverse order of operations, allowing an improved formula.

**Yes.** Apply the quotient-digit theorem to the sequence and one fixed multiple of it. The second digit forces a carry to vanish. This recovers the original polynomial formula for every $n\ge2$ at sufficiently large bases. A common linear factor removes the additive correction, includes $n=1$ and permits any order $d\ge1$.

For a nonnegative integer sequence with an integral recurrence, write $\sum t_i z^i=P(z)/Q(z)$, with $Q(z)=1+\sum_{j=1}^d q_jz^j$ and $\deg P<d$. Set $M=\sum |q_j|$, $X=c^n$, $B=X^dQ(1/X)$ and $U=X^{n+d-1}P(1/X)$. Then

$$
t_n=\big((X+2M)U\bmod ((X+2M)B)\big)\operatorname{div}X^d.
$$

One base threshold works for all positive indices. The modulus degree increases by one. The [proof](PROOF.md) also explains the extra power of $X$ in the journal display, gives a counterexample to that display and derives the intended version with the original modulus when $d\ge2$.

## Earlier work and scope

[Prunescu and Sauras-Altuzarra](https://doi.org/10.1080/10236198.2025.2530478) give div-mod extraction. [Prunescu](https://doi.org/10.1016/j.jsc.2025.102433) already proves a mod-div representation. We use the precise normalization of [his preprint, Theorem 7](https://arxiv.org/pdf/2406.06436v1#page=6). Its §7 gives special cases without a correction, and §9 gives examples. The basic mixed-radix identity is also classical, for example [Isabelle/HOL, §8.4](https://isabelle.in.tum.de/website-Isabelle2009/dist/Isabelle/doc/tutorial.pdf#page=177).

The contribution is the arithmetic passage from two quotient digits to a pure power as final divisor, including a uniform construction without a correction for arbitrary coefficient signs. A search through 12 December 2026 across the source versions, related and citing papers, repositories and public indexes did not locate this deduction. Index coverage was incomplete.

## Verification

The [Lean 4.35.0 setup](../../lean/README.md) pins the dependencies. The audit covers 31 named declarations in nine modules and permits only `propext`, `Classical.choice` and `Quot.sound`. Its root [`lean/ModDivOffset.lean`](../../lean/ModDivOffset.lean) includes [`lean/ModDivAnswer.lean`](../../lean/ModDivAnswer.lean) and their dependencies.

* `DigitTransfer.representation` covers natural-valued sequences with a recurrence over any field of characteristic zero. It derives an integral recurrence, possibly of a different order.
* `DigitTransfer.improved` gives the common-factor formula for a prescribed integral recurrence. `DigitTransfer.classical_offset` retains the original polynomials when $d\ge2$.
* `DigitTransfer.div_mod_input` proves the digit theorem needed here by finite arithmetic, and `DigitTransfer.scaled_digit` handles the carry. The proof uses no assumptions about a numerically tested range.

The signed-sequence observation, source comparison and literature assessment are outside these formal statements. The Python checks illustrate the formulas and exercise both sides of the indexing discrepancy. No numerical check is needed for the universal theorems.

From the repository root run

```sh
python3 -B results/recurrence-mod-div/verify.py
cd lean
lake exe cache get
lake env python3 -B check.py ModDivOffset
```

AI systems developed and formalized the proof and independently checked the argument and its scope.
