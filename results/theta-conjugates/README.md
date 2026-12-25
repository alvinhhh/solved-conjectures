# The sharp bound for palindromic conjugates

[Catalogue](../../README.md) · [Proof](PROOF.md) · [Lean theorems](../../lean/ThetaConjugates.lean) · [Finite checks](verify.py)

**✅ Fully Lean verified · Unrefereed · 25 December 2026 UTC**

Cut a word $v=xy$, apply an antimorphic involution $\theta$ to the suffix and put it in front. How many distinct words $\theta(y)x$ can be fixed by $\theta$ if $v$ itself is not fixed?

**The maximum is three.** In fact at most three cut positions work, even counting positions that give the same word.

[Currie, Maity and Rampersad, §7](https://arxiv.org/abs/2612.29551v1) ask whether five are possible. They prove the upper bound five and settle squares, including an example with three outputs. [AFTD OP-4089](https://rainwangphy.github.io/aftd-platform/blog/2026-12-23-op-4089/) lowers the general upper bound to four and rules out four representations of the form $xuu$ with $x$ fixed and $u$ nonempty. The remaining case is three such representations together with a different kind of cut. The two reflection symmetries would force a period shorter than the least period.

A bounded search through 25 December 2026 found no earlier exclusion of four in general. Coverage of recent proceedings and citations was incomplete.

## Verification

[Lean setup](../../lean/README.md). From the repository root run

```sh
(cd lean && lake env python3 -B check.py ThetaConjugates)
python3 -IB results/theta-conjugates/verify.py
```

* [ThetaWords.conjugate_bound and ThetaWords.sharpness](../../lean/ThetaConjugates.lean) give the bound and its attainment using the definition on words. [The reduction to letters](../../lean/ThetaAntimorphism.lean) needs no restriction on the size of the alphabet. The lower bound uses Example 4.7(2) of the paper.
* [ThetaWords.three_cuts](../../lean/ThetaConjugates.lean) counts cut positions. The proof derives [period restrictions for three square cuts](../../lean/ThetaShape.lean) and [excludes a simultaneous middle cut](../../lean/ThetaMixed.lean).
* [Section 8](PROOF.md#8-a-primitive-witness-for-every-involution) adds a written construction attaining three on a primitive word for every prescribed involution on at least two letters.
* The optional checker evaluates both examples, enumerates words up to renaming letters through length 8 and tests sets of cuts through length 32. For the last check it merges the equalities forced by the cuts, including their images under the letter involution. The resulting classes give a word from which every other solution arises by letter identification. If that word is fixed, every solution is fixed. Among nonfixed words this test admits 30 triples of cuts and no quadruple. The shortest example with three cuts has length 16.
