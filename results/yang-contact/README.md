# Crossing sharp power-mean bounds

[Catalogue](../../README.md) · [Proof](PROOF.md) · [Lean](../../lean/YangContact.lean) · [Exact checks](verify.py)

**🟡 Partial Lean · Unrefereed · 25 December 2026 UTC**

[Yang, Conjecture 1, p. 724](https://files.ele-math.com/articles/jmi-07-65.pdf#page=14) asks whether the sharp power-mean upper bound for the Neuman–Sándor mean decreases with the order throughout his interval.

**No.** At the pair $(64,1)$ increasing the order from $7/6$ to $6/5$ raises the bound from below $36.7198$ to above $36.8566$. In fact the sharp upper curves at any two distinct admissible orders cross exactly once. Yang already established the sharp constants and interior maximizers. At an interior contact, two different upper curves cannot both touch because their logarithmic derivatives differ. This gives a short disproof independent of the numerical example. No claim of historical priority is made.

## Verification

[YangContact](../../lean/YangContact.lean) proves the contact and comparison argument for positive scaled power means under the stated differentiability, upper-bound and contact hypotheses. The identification with Yang’s sharp bounds, the real-variable analysis, the exact fixed-pair example and the conclusions for the extended family are written arguments. The standard-library Python checker brackets both roots and the sharp bounds with rational arithmetic.


From the repository root run `python3 -IB results/yang-contact/verify.py` with assertions enabled and `(cd lean && lake env python3 -B check.py YangContact)` for the formal part.
