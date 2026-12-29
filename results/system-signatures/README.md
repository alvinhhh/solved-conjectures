# Counterexamples to two conjectures on coherent-system signatures

[Catalogue](../../README.md) · [Proof](PROOF.md) · [Lean theorem](../../lean/SignatureAnswer.lean) · [Exact checks](verify.py)

**✅ Fully Lean verified · Unrefereed · 29 December 2026 UTC**

A system’s signature records the probability that the system stops working at the first component failure, the second, and so on. Does knowing which of those probabilities are positive guarantee the shape conditions in [Theorem 2.1 of Amini-Seresht, Khaledi and Kochar](https://web.pdx.edu/~kochar/Papers/d_papers/2020/JAP%202020.pdf#page=9)?

**No.** Three systems with six components refute all three assertions in the [two conjectures on p. 170](https://web.pdx.edu/~kochar/Papers/d_papers/2020/JAP%202020.pdf#page=15). The conditional comparison theorem remains valid.

| Possible failure ranks | What goes wrong |
| --- | --- |
| 1 through 3 | The ratio in (9) drops from $23/5$ to $4$ between ranks 2 and 3. |
| 4 through 6 | The ratio in (10) rises from $4$ to $23/5$ between ranks 4 and 5. |
| 3 and 4 | The score in part (c)(i) rises arbitrarily close to zero, so no split point works. |

All three systems appear in [Navarro’s catalogue](https://webs.um.es/jorgenav/miwiki/doku.php?id=coherent_systems). The [explicit calculations](PROOF.md#explicit-six-component-witnesses) identify the rows. We make no claim of priority for the examples. For earlier work on distortion functions see [Navarro et al.](https://doi.org/10.1002/asmb.1917).

## What Lean proves

[`LifeSignature.signature_counterexamples`](../../lean/SignatureAnswer.lean) holds for any atomless probability law on the real line, with six independent draws from that law. The [probability calculation](../../lean/SignatureLaw.lean) rules out ties almost surely and uses label symmetry to show that every given set of survivors after $k$ failures has probability $k!(6-k)!/720$. The [finite counts](../../lean/SignatureCounts.lean) check coherence, including relevance of every component. The proofs then check [both ratio inequalities](../../lean/SignatureRatios.lean) at positive denominators and exclude every proposed interval for [the score](../../lean/SignatureFormula.lean).

The [written construction](PROOF.md#a-single-construction-for-every-relevant-support) gives counterexamples for every admissible interior block and shows that three possible failure ranks are necessary and sufficient for a counterexample on a prefix or suffix. The [lifetime comparisons](PROOF.md#failure-of-the-actual-lifetime-comparisons) are also written results.

From the repository root run

```sh
(cd lean && lake env python3 -B check.py SignatureAnswer)
python3 -IB results/system-signatures/verify.py
```

The Python check uses exact rational arithmetic for systems of sizes four through ten and their duals. It requires Python 3.10 or later. Its checks also run with `-IBO`.
