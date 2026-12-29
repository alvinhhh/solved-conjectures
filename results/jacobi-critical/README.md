# When critical points leave the interval

[Catalogue](../../README.md) · [Counterexample](PROOF.md) · [Lean theorem](../../lean/JacobiExamples.lean) · [Sources](sources.md)

**✅ Fully Lean verified · Unrefereed · 29 December 2026 UTC**

Borrego-Morell and Pijeira-Cabrera [asked](https://arxiv.org/pdf/1303.2479#page=10) whether all critical points of the Jacobi differential polynomial stay simple, lie in $[-1,1]$ and interlace the ordinary zeros when the denominator has degree greater than one.

**No.** Take the weight $1/(x^2+10^{-8})$ on $[-1,1]$ and degree seven. Four critical points lie inside the interval. The other two are purely imaginary. Prescribing a different zero changes only the constant term, so it cannot restore interlacing.

The [short proof](PROOF.md) reduces the derivative to a cubic in $x^2$. A bound on one integral ratio forces a negative root. The [classification](classification.md) shows how the pair moves as the positive constant $b$ in $1/(x^2+b)$ increases. The two points meet at zero, giving a double critical point, then split into two real points. Strict interlacing holds exactly above that threshold.

## Verification

The [formal proof](FORMAL.md) starts from the measure, derives the differential equation and verifies the counterexample. It also proves the degree-seven classification and encloses the threshold. From the repository root, run

```sh
(cd lean && lake env python3 -B check.py JacobiInterlace JacobiEnclosure)
```

The [extension to other degrees](transition.md) treats symmetric Jacobi weights and the Hermite weight. It has a written proof. The two supplementary rational checks use only the Python standard library. From this directory, run

```sh
python3 -IB verify.py
python3 -IB transition_check.py
```

Both checks also run under `-IBO`. Passing `--bad` changes a polynomial identity and should produce a nonzero exit status.
