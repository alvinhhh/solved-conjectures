# Log-concavity of graded hook Specht dimensions

**🟡 Partial Lean · Unrefereed · 26 December 2026 UTC**

For every integer $e\ge3$ and every hook $(r+1,1^n)$, the coefficients of the graded Specht dimension form a log-concave sequence with no internal zeros. This proves the hook clause of [Hwang, Jang, Oh and Oh, Conjecture 2(2)](https://arxiv.org/pdf/2612.40405v1#page=3). The two-row clause and part (1) are separate questions.

The [proof](PROOF.md) represents the degree by the weight of a subset. It couples adjacent sums and compares the average number of exchanges raising the weight by one. The ratio of two successive coefficients can then only decrease.

[Earlier work](https://github.com/JuryBu/swarm_math/blob/7aaae220c85b49946b29ee9cc4f8b91fbbae6263/results/311_hwang_jang_oh_oh_hook_specht_graded_dim_log_concavity/README.md) gives the subset model and proves the claim for short arms or legs and for sufficiently unbalanced hooks. The exchange argument removes the length restrictions.

## Verification

[HookShift.lean](../../lean/HookShift.lean) proves the pointwise exchange bound for all feasible integer shifts. [HookMean.lean](../../lean/HookMean.lean) proves the move identities, the conditional estimates, the finite averaging step under the stated mass and reversal hypotheses, and the final inequality given the mean comparisons. The tableau reduction, rearrangement, coupling and verification of the distributional hypotheses are written arguments.

Follow the [Lean instructions](../../lean/README.md) to check both modules. Run the [independent finite checks](verify.py) from this directory with Python 3.

```sh
python3 -IBO verify.py
```
