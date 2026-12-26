# Comparisons in frustrated parking functions

[Catalogue](../../README.md) · [Proof](PROOF.md) · [Exact means](MEANS.md) · [Joint limit](LIMIT.md) · [Lean theorem](../../lean/FrustratedAnswer.lean) · [Checks](verify.py)

**✅ Fully Lean verified · Unrefereed · 26 December 2026 UTC**

[Hallam, Molebash and Porter, Question 4.2, p. 19](https://arxiv.org/pdf/2609.35638v1#page=19) ask for the distributions of ascents, descents and plateaus. We compare adjacent entries of the preference word, with no extra endpoint. The [recurrence](PROOF.md#2-joint-distribution) gives the joint count for every length and every triple of counts. For example, among the 15 successful length-three words, seven have one ascent and one descent, and one has two plateaus.

The state records the height after the last arrival and the rank of its preference. When the next rank is larger there is an ascent. Equal ranks give a plateau if the height stays the same or decreases. Every other transition gives a descent.

## Verification

[FrustratedRun](../../lean/FrustratedRun.lean) specifies the parking rule. If a preference is occupied, the car needs a vacant spot strictly to its right and takes the largest such spot. Lean uses positions numbered from zero. [FrustratedCode](../../lean/FrustratedCode.lean) proves that the codes give every successful word uniquely. [FrustratedComparisons](../../lean/FrustratedComparisons.lean) proves the local rule for every adjacent comparison. [FrustratedWords](../../lean/FrustratedWords.lean) gives a complete enumeration without duplicates, including the empty word.

The theorem `Frustrated.question_4_2` proves that `distribution n (a,d,p)` equals the count in any complete duplicate-free listing of successful words. The existence of such a listing follows from `words_nodup` and `mem_words`. The recurrence pulls a terminal indicator back one step at a time. The paper formulation propagates the counts forward.

The refinement by lucky cars, the efficient evaluation algorithm, the plateau formula, the means and the limiting distribution are written supplements. For a uniform successful word, the plateau count tends to a Poisson law of mean one, independent in the limit of the normalized ascent count.

Run `python3 -IB verify.py` with Python 3.8 or later. The script checks all 50,069 nonempty preference words through length six, including failed runs. It also checks the empty word, and compares row-sum evaluation, exact means and plateau moments with the recurrence through length ten.

Run the formal check from the repository root with the [pinned Lean environment](../../lean/README.md).

~~~sh
(cd lean && lake env python3 -B check.py FrustratedAnswer)
~~~
