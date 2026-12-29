# Crossing sharp power-mean bounds

[Catalogue](../../README.md) · [Proof](PROOF.md) · [Lean theorem](../../lean/YangAnswer.lean) · [Numerical example](verify.py)

**✅ Fully Lean verified · Disproof of Conjecture 1 · Unrefereed · 29 December 2026 UTC**

[Yang’s Conjecture 1, p. 724](https://files.ele-math.com/articles/jmi-07-65.pdf#page=14) asks whether increasing the order always lowers the sharp power-mean upper bound for the Neuman–Sándor mean, with the two arguments held fixed.

**No.** Choose any two orders $p<q$ in Yang’s interval. The bound of order $p$ touches the mean at a pair $(1,x_p)$. At that same pair the bound of order $q$ is strictly higher. At $(1,x_q)$ the inequality reverses. As the smaller argument moves from zero to one, the two bounds cross exactly once.

Yang identified the points of contact. The reason the two orders cannot share one is that their logarithmic derivatives there would have to agree. At a fixed $0<x<1$, the derivative $x^{p-1}/(1+x^p)$ strictly decreases with $p$.

## What Lean proves

[YangAnswer](../../lean/YangAnswer.lean) defines the multiplier from the unique root of [equation (2.8)](https://files.ele-math.com/articles/jmi-07-65.pdf#page=7). The proof derives existence and uniqueness of that root, shows that the resulting constant is the least possible over **all** unequal positive pairs, and includes the upper endpoint of the order interval. It then proves the crossing theorem and gives a fixed pair for which even weak decrease fails. The earlier [contact argument](../../lean/YangContact.lean) is one step of this proof.

The [written proof](PROOF.md) also gives a concrete example. At $(64,1)$ the bound rises from below $36.7198$ at order $7/6$ to above $36.8566$ at order $6/5$. The numerical brackets, extensions to other means and optimization results are supplementary. The Lean disproof uses no numerical estimates from the checker. We make no claim of historical priority.

From the repository root, run the first command for the formal proof and the second for the rational bounds on the example.

```sh
(cd lean && lake env python3 -B check.py YangAnswer)
python3 -IB results/yang-contact/verify.py
```
