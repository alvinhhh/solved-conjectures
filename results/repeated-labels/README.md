# Repeated labels in order graphs

**🟡 Partial Lean · Unrefereed · 15 December 2026 UTC**

[Proof](PROOF.md) · [Open problem 5](https://arxiv.org/pdf/2610.39311v2#page=14) · [Lean comparison](../../lean/RepeatAnswer.lean) · [Checker](verify.py)

Ruben Becker, Adrián Gómez-Brandón, Gonzalo Navarro and Nicola Prezza ask in *Tight Asymptotic Bounds on the Size of Order Graphs* (2026) whether the lower bound of Theorem 6 holds with repeated labels, and whether allowing repetition can ever save edges.

**The bound fails and repetition can save edges.** With a single extra use of the first label we can serve every requirement with $O(2^d)$ edges. The distinct-label minimum is at least of order $2^d\sqrt d$. Even for vertex-simple witnesses there is a strict saving at dimension 153. The exact first dimension remains undetermined.

The paper already explains why the last-edge counting proof breaks. The construction moves the marked label again at its turn in sorted order, allowing all markings to share the remainder of the path. A bounded search found no earlier resolution. Priority is unconfirmed. This question is separate from [the asymptotic unidirectional problem](../order-graphs/PROOF.md).

## Verification

[RepeatTree](../../lean/RepeatTree.lean) and [RepeatCover](../../lean/RepeatCover.lean) count and cover move-to-front traces, using [SharedTrace](../../lean/SharedTrace.lean). In [RepeatValid](../../lean/RepeatValid.lean), `OrderCover.repeated_valid` proves the simultaneous construction on any list of $d\ge2$ distinct labels with at most $3\cdot2^d-3$ legal edges. Every witness starts with its marked label and uses each label at most once thereafter. `OrderCover.open_five` proves the strict inequality against the Theorem 6 expression at $d=224,m=113$, using labels 0 through 223. The formal traces allow vertex returns. The vertex-simple refinement, improved count, dimension 153 comparison, distinct-label lower bound and asymptotic comparison are written arguments.

The checker reconstructs every required trace in dimensions 3 through 12 for both constructions. It detects returns in the unmodified walks, rejects any return in the modified paths, checks the final permutation and edge bounds, and compares the large integers directly.

From the repository root with the [pinned setup](../../lean/README.md), run

```sh
python3 -IB results/repeated-labels/verify.py
cd lean
lake exe cache get
lake env python3 -B check.py RepeatAnswer
```
