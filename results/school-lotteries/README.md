# When school lotteries improve deferred acceptance

[Catalogue](../../README.md) · [Proof](PROOF.md) · [Lean example](../../lean/TieChoice.lean) · [Checks](verify.py)

**🟡 Partial Lean · Unrefereed · 25 December 2026 UTC**

[Csáji and Pejó, §7.4, question 3](https://arxiv.org/pdf/2612.20677v1#page=29) ask which mechanisms besides random serial dictatorship can improve when their lotteries are correlated. They specifically mention student-proposing deferred acceptance.

**Deferred acceptance can improve even with the joint lottery fixed before students report.** Each school keeps exactly its original distribution of strict priorities. Relative to independent tie-breaking, every student weakly gains at every rank cutoff and every complete preference profile. Each event that varies with tie-breaking improves strictly. Every draw still uses ordinary deferred acceptance.

The [proof](PROOF.md) characterizes the priorities admitting this improvement in a class of one-seat markets. Every school has a distinct first-priority student, called its owner. Every school has at least one outsider in its second tier. Draw an arrow from each owner to each school where that owner is in the second tier. Improvement is possible exactly when these arrows contain a directed cycle. Section 7 also gives an exact criterion when the lotteries at every group of at most $h$ schools must stay mutually independent.

With two schools and one outsider, suppose the owners prefer to trade and each school ties both remaining students. Independent lotteries allow a trade with probability $1/4$. One common student order gives $1/3$. A common coin favoring both visitors at once gives the best possible $1/2$. Other profiles never lose.

The comparison is for independent tie-breaking on complete lists. It makes no general claim against a common order or for unrestricted priorities. [Section 8](PROOF.md#8-relation-to-other-lottery-designs) discusses prior results on correlated priorities and lotteries chosen after seeing preferences. Searches for this particular report-independent characterization were limited. Priority is uncertain.

## Verification

[Lean](../../lean/TieChoice.lean) proves the three-student example for every profile and refinement. It checks proposal rounds, termination, stability, strategy-proofness, school marginals and the three trade probabilities. The general characterizations and optimality argument are written proofs. The supplementary checker runs 372,392 deferred-acceptance computations on 5,296 profiles, plus 92,160 computations on 2,304 representative profiles for the joint-law extension.

Run from the repository root using the [pinned Lean project](../../lean/README.md).

~~~sh
(cd lean && lake env python3 -B check.py TieChoice)
python3 -IB results/school-lotteries/verify.py
~~~
