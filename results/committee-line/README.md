# Shortest committee paths on a single-peaked axis

[Catalogue](../../README.md) · [Proof](PROOF.md) · [Lean theorems](../../lean/CommitteeLine.lean) · [Exact checks](verify.py)

**✅ Fully Lean verified · Unrefereed · 25 December 2026 UTC**

[Dong and Peters, last paragraph of Section 7](https://arxiv.org/pdf/2612.13647v1#page=21) ask about reconfiguration on restricted preference domains. Can two locally stable committees on a single-peaked profile always be connected while retaining local stability?

**Yes, in exactly $k-|A\cap B|$ swaps.** No shorter path is possible even if all intermediate committees are allowed. The same guarantee holds for proportionality for solid coalitions (PSC), rank-JR and ordinary rank-PJR. A single path preserves every one of these conditions shared by the endpoints.

Take the first name along the axis that belongs to just one committee. From that end of the path, replace this name by the first one unique to the other committee. Repeat from the two current ends. The procedure only uses the axis and the two committees.

The exchange is the one used by [Dong, Frank, Peters and Suksompong, Theorem 5.1](https://arxiv.org/pdf/2504.15157v1#page=17) for justified representation with interval approval sets. The extension here tracks the number of winners in every interval at once. This lets the same path preserve several ordinal requirements, including quotas larger than one.

[Corollary 3.2](https://arxiv.org/pdf/2612.13647v1#page=4) and [Example 1](https://arxiv.org/pdf/2612.13647v1#page=5) already give PSC connectivity in general and show why attaining the shortest possible length is an extra conclusion. This answer concerns the single-peaked case. Single-crossing preferences, rank-PJR+ connectivity and the anonymous rule question are separate. A targeted search found no earlier statement covering locally stable committees on a single-peaked axis. This is a short consequence of the earlier exchange argument.

## Verification

From the repository root, [use the pinned Lean project](../../lean/README.md) and run

```sh
(cd lean && lake env python3 -B check.py CommitteeLine)
python3 -IB results/committee-line/verify.py
```

In [CommitteeLine](../../lean/CommitteeLine.lean), `stable_paths`, `solid_paths`, `jr_paths` and `pjr_paths` give the four guarantees. `joint_paths` handles joint stability, PSC and rank-PJR, which includes rank-JR. `Preserved.both` combines any two of the invariants. `Path.lower` proves the length lower bound. The arguments quantify over the full finite profiles and committees, with the ranking convention specified in the [proof](PROOF.md). The audited results use only the standard Lean axioms.

The optional Python program checks all 4,706 ordered pairs of equal-size sets on axes of one through seven names. It also evaluates the rules directly on all 330 anonymous single-peaked four-voter profiles on a fixed four-candidate axis. The tests include the case of a blocking group exactly at quota.
