# Pure equilibria with nobody at home

[Catalogue](../../README.md) · [Proof](PROOF.md) · [Lean](../../lean/BakersMillers.lean) · [Exact checks](verify.py)

**🟡 Partial Lean · Unrefereed · 15 December 2026 UTC**

## Question and answer

Morteza Alimi, Merlin de la Haye, Pascal Lenzner, Šimon Schierreich, Alexander Skopalik and Marcus Wunderlich, [*Bakers and Millers with Participation Cost*](https://arxiv.org/abs/2612.15868v1), [§6, p. 7](https://arxiv.org/pdf/2612.15868v1#page=7), ask whether one can decide if a pure Nash equilibrium exists with no agent at home. The PDF title uses the plural *Costs*.

At a regular site each participant receives the number of opposite-type participants divided by the number of their own type, including themselves, less their personal cost at that site. Home gives zero and remains available as a deviation. A full equilibrium can leave some sites empty.

| Cost classes of [Figure 1](https://arxiv.org/pdf/2612.15868v1#page=3) | Decision complexity | Argument |
| --- | --- | --- |
| General | Strongly NP-complete | Two fixed positive regular costs force occupied sites to have three bakers and one miller. |
| Location-uniform | Polynomial | Sort costs within each type, then use a dynamic program over occupied sites. |
| Type-uniform, agent-uniform and the two intersections with location-uniform | Polynomial | Guess two entry bounds, then use a dynamic program over sites and population totals. |

These conclusions use an explicit agent list and binary rational costs. In the hardness construction every full equilibrium is strict. The positive algorithms allow ties.

## Sources and prior work

[Theorem 1](https://arxiv.org/pdf/2612.15868v1#page=4) decides whether anyone can participate. [Theorem 2 and its proof](https://arxiv.org/pdf/2612.15868v1#page=11) encode maximum coverage for welfare optimization. Here every agent must participate. The reduction uses the same idea of placing element bakers at set locations and uses a positive miller cost to force an exact load. Its source problem is [Exact Cover by 3-Sets, SP2](https://intranet.csc.liv.ac.uk/~ped/teachadmin/COMP202/annotated_np.html).

On 15 December 2026 the [source record](https://arxiv.org/abs/2612.15868) listed v1, submitted 9 December. Searches used the identifier, both title variants, full participation, pure equilibria, the authors and related repository terms. The [reference catalogue](https://github.com/1337isnot1337/solved-conjectures/tree/26e8ea0280ab43a5507e500fb890d152258134fd), [Flare](https://github.com/FlareZ123/sniper/tree/953b5481022c7dfae42c68a216a0e22bad615907), [TrureTuring](https://github.com/the-omega-institute/trureturing/tree/2d94fb70c0e1ab5367888eae0915eb9f305f6265), [AFTD](https://github.com/rainwangphy/aftd-platform/tree/c98cdd45ea4fad6d9ad0cac28188c81e762c9b87) and [SCOPE](https://github.com/SCOPE-Science/SCOPE2026/tree/213b68b61c092f4355816dd0f2f5120641e70332) were among the collections checked. Hits for Bakers and Millers in SCOPE concerned coalition and core variants. No matching resolution of this full-participation question was identified. This recent paper may be incompletely indexed, and the searches cannot establish priority.

## Verification

[BakersMillers.lean](../../lean/BakersMillers.lean) defines payoffs and every unilateral deviation for full profiles of the reduction. For each placement of the labelled millers, `BakersMillers.full_participation` proves that the selected triples cover each baker exactly once if and only if a baker placement gives a full pure Nash equilibrium. `unique_completion` and `nash_strict` prove uniqueness for a fixed miller placement and strictness. The module also verifies the entry-bound test, the effect of an extra competitor and the local sorting exchange.

The NP-completeness of the source problem, encoding and running-time arguments, the conversion between labelled and unlabelled covers and both dynamic programs are in the [written proof](PROOF.md). The local comparison lemmas do not formalize the algorithms. All 15 registered declarations passed clean Lean 4.35.0 compilation, fresh import and kernel replay, with reported axioms contained in `propext`, `Classical.choice` and `Quot.sound`.

Follow the [pinned setup](../../lean/README.md), then run from the repository root.

```sh
(cd lean && lake env python3 -B check.py BakersMillers)
python3 -B results/bakers-millers/verify.py
```

The optional Python 3.10+ checker examines 85,748 full profiles on nine exact-cover examples and finds 15 full equilibria, all strict. It compares each decision algorithm against direct rational deviation tests on 384 seeded instances per class, with additional cases for home ties and opposite cost orderings. These finite checks are independent of the general arguments.
