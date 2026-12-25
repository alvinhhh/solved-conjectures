# Minimum spread under the doubling rule

[Catalogue](../../README.md) · [Proof](PROOF.md) · [Lean endpoint](../../lean/CupSpreadOriginal.lean) · [Finite checks](verify.py)

**🟡 Partial Lean · Unrefereed · 25 December 2026 UTC**

**Priority correction · 25 December 2026.** [JuryBu’s earlier solution](https://github.com/JuryBu/swarm_math/blob/9772cfb8e32d08bc250e318656766a9b3f06dee7/results/58_freudenberg_schurenberg_doubling_spread_q4_lean4/README.md) of Freudenberg and Schürenberg’s fourth question in §6 gives the same minimum spread for every number of fields. It also treats the rule that forbids emptying a field. We missed this 23 December result in our original search and have removed the entry from the count of original resolutions.

[Freudenberg and Schürenberg, §6, fourth question](https://arxiv.org/html/2612.34504v1#S6) ask for the smallest reachable difference between the largest and smallest counts in a doubling game.

For $k\ge3$ divide the initial counts by their gcd $g$. If the normalized game can reach a fair state, the minimum in the original game is $0$ or $g$ according as the normalized total is or is not divisible by $k$. **Otherwise it is exactly $2g$.** The [test](PROOF.md#formula) uses a division with remainder and a count of odd entries. One and two fields are covered [separately](PROOF.md#one-and-two-fields).

The source gives the fairness criterion and the basic transfers. The additional step is to reach targets using both even neighbors of an odd value, retiring the smaller even targets first.

## Verification

Follow the [pinned Lean setup](../../lean/README.md), then run from the repository root

```sh
(cd lean && lake env python3 -B check.py CupSpreadOriginal)
python3 -IB results/doubling-spread/verify.py
```

* [Original moves](../../lean/CupSpreadOriginal.lean) include equality and locked zeros. `CupSpread.original_scaled_exact_two` proves the optimum $2g$ **given** failure of normalized fairness and a normalized path to spread at most two.
* [Retirement](../../lean/CupSpreadConstructive.lean) proves the doubling loop and the one-field path under the binary absorption contract of Lemma 4.3. The active size, total and cover inequalities are input bounds. The cover bound is needed only below the target.
* [Odd-field adjustment](../../lean/CupSpreadCup.lean) proves donor existence and repeated transfers under the cup contract of Lemma 4.5. [Target arithmetic](../../lean/CupSpreadTargetArithmetic.lean) produces concrete finite lists under the stated parity and distance hypotheses.

The source lemmas, choice of target by cases, global induction over the active fields, final two-field step and full formula are written arguments. The Python check computes true optima by reverse graph search, starting with the smallest terminal spreads. Sorting is valid because moves commute with permutations. It tests 83,235 positive starts with one through six fields, including paths that empty a field. No computation is needed in the proof.
