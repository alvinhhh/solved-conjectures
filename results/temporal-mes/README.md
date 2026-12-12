# Completing the Method of Equal Shares in temporal voting

[Catalogue](../../README.md) · [Proof](PROOF.md) · [Lean](../../lean/MES.lean) · [Exact check](verify.py)

**✅ Fully Lean verified · Unrefereed · 11 December 2026**

**Can every chronological MES run be completed to satisfy proportional justified representation when all approval sets are nonempty?** No. There is a profile with one approval per voter per round for which every possible run and every completion fail even justified representation (JR). Giving the person who fills the remaining rounds full knowledge of the future does not help.

Nikhil Chandak, Shashwat Goel and Dominik Peters ask the question in [§7, p. 17:27, second open problem](https://dominik-peters.de/publications/perpetual-proportional-jair.pdf#page=27) of [*Proportional Aggregation of Preferences for Sequential Decision Making*](https://doi.org/10.1613/jair.1.18660), JAIR 85 (2026), article 17. The setting is their semi-online rule in §3.3.2. Every funded decision stays fixed.

## Why it fails

The profile is the authors’ [Figure 7](https://dominik-peters.de/publications/perpetual-proportional-jair.pdf#page=14). They show that MES stops after seven rounds. The key is to choose the group **after** seeing the three remaining winners. Among the 30 voters who lost every early round, at least 27 still have no approved winner. They agreed in seven rounds, so even the smallest such group qualifies for JR.

The authors already use a related subgroup argument for a different axiom in [Appendix B.1](https://dominik-peters.de/publications/perpetual-proportional-jair.pdf#page=36). The inference here concerns all completions under ordinary JR and PJR. Figure 7 can succeed under Offline MES, which can reorder the rounds before committing to winners.

## Sharp loss for bounded menus

The [written extension](PROOF.md#sharp-loss-with-bounded-menus) determines the exact worst deficit after choosing the best completion. With $r$ unfinished rounds and at most $m$ options in each, it is $\lfloor r(1-1/m)^r\rfloor$ for $1\le r<m$. Three options always permit a PJR completion. Four can force failure. This additional theorem is outside the Lean badge.

## Verification

[Rebuild instructions and pins](../../lean/README.md) use Lean 4.35.0. From the repository root, after dependency setup, run

```sh
(cd lean && lake env python3 -B check.py MES)
python3 -B results/temporal-mes/verify.py
```

`Temporal.Figure7.counterexample` proves validity, existence of a run, its forced stopping point for every run, existence of completions, and failure of both JR and PJR for every completion. `Temporal.not_always_completable` negates the universal statement, allowing a favorable choice of run. The proof uses real budgets and caps. Both declarations use only `propext`, `Classical.choice` and `Quot.sound`.

The independent Python calculation uses rational prices and checks all $31^3=29\,791$ suffixes of Figure 7 and all 16 suffixes of the four-option example. The proofs do not rely on enumeration.

## Prior work checked on 11 December 2026

We compared the journal article with [arXiv v1](https://arxiv.org/pdf/2306.14858v1#page=9), [v2](https://arxiv.org/pdf/2306.14858v2#page=24) and [AAAI 2024](https://dominik-peters.de/publications/proportionality-perpetual-proceedings.pdf#page=5). The earlier impossibility allows empty ballots. The proceedings call the journal’s PJR condition *Strong PJR*. The journal text [before Theorem 4.7](https://dominik-peters.de/publications/perpetual-proportional-jair.pdf#page=13) distinguishes specific completion procedures from arbitrary completions.

Searches covered author pages, citing works, preprints, conference programs, forums, repositories and the [reference catalogue](https://github.com/1337isnot1337/solved-conjectures/tree/68cd93d755cb0263d3aaec2acce9d6334cb2c87e). We searched for MES completion, nonempty approvals, Strong PJR, temporal and perpetual voting, and additive representation deficits. Nearby results include [Elkind et al., Proposition 7.4](https://arxiv.org/pdf/2502.05949#page=7) on EJR, [Phillips et al., Theorem 3.14](https://ifaamas.org/Proceedings/aamas2026/pdfs/SWJZ9796.pdf#page=6) on weak EJR+, and [Borodin and Lueger, §4.3](https://arxiv.org/pdf/2603.26504#page=9) on early stopping. We found no earlier explicit all-completions conclusion with nonempty ballots or matching sharp deficit formula. Citation coverage was incomplete, so priority remains provisional.

AI systems developed the arguments, formalized the counterexample and independently checked the mathematical claims.
