# A partial swap is not always best at half mixing

[Catalogue](../../README.md) · [Proof](PROOF.md) · [Lean theorem](../../lean/QutritAnswer.lean) · [Exact calculation](verify.py)

**✅ Fully Lean verified · Unrefereed · 29 December 2026 UTC**

Fix two quantum states and mix them with a partial swap. Which setting gives the two outputs the most mutual information? For two qubits, half mixing is optimal. [Zhang, Wang and Chen](https://arxiv.org/pdf/1708.02487v2#page=8) conjectured the same for every dimension.

**Three levels suffice to disprove the conjecture.** For the [two full-rank states](PROOF.md#an-exact-witness) below, change the mixing parameter from $1/2$ to
$$
t=\frac{4398050705409}{8796093022210}.
$$
The mutual information increases by more than $334\cdot10^{-15}$ nats. The inputs are identical across the two experiments. The comparison answers the question about fixed inputs, leaving optimization over the states themselves aside.

## Two proofs

* **Compare the outputs.** The [Lean proof](../../lean/QutritAnswer.lean) checks the inputs, both output matrices at both settings and a strict entropy gain. It isolates the three eigenvalues of each matrix and bounds logarithms by rational numbers. An [independent calculation](verify.py) starts with the joint state and uses traces of matrix powers. It bounds the gain between $334296$ and $334297$ units of $10^{-18}$ nats.
* **Differentiate at the midpoint.** The [analytic proof](PROOF.md) shows why the gain has a sign. Two determinants differ by a positive constant while the relevant cofactors agree. The midpoint derivative is strictly positive. The [resolvent calculation](../../lean/SwapSign.lean) is formalized. The differentiation argument and the extension to almost every pair of positive definite inputs in each dimension at least three are written proofs.

## Reproduction

After setting up the [pinned Lean project](../../lean/README.md), run these commands from the repository root.

```sh
(cd lean && lake env python3 -B check.py QutritAnswer SwapSign)
python3 -IB results/partial-swap/verify.py
python3 -IBO results/partial-swap/verify.py
```

Both Python commands use only the standard library and check the same strict bounds.
