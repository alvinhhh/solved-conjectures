# Paley tournaments with $(p-1)/2$ faces per die

[Catalogue](../../README.md) · [Proof](PROOF.md) · [Lean theorem](../../lean/PaleyMain.lean) · [Examples](verify.py)

**✅ Fully Lean verified · Unrefereed · 12 December 2026 UTC**

**Answer.** For every prime $p>3$ with $p\equiv3\pmod8$, there is a uniform construction of $p$ fair dice with $m=(p-1)/2$ faces each. The dice use $1,\ldots,pm$ exactly once. For distinct labels $i,j$ modulo $p$, die $i$ beats die $j$ with probability greater than $1/2$ exactly when $j-i$ is a square. The same recipe works for $p\equiv7\pmod8$. At $p=3$, one face per die forces a total order, so the directed triangle is impossible.

The construction uses a row for each nonzero square. A translation chosen by following two partial sums of the quadratic character makes the total keys of the nonzero labels equal. The second partial sum guarantees that inserting zero at the median also gives all the right comparisons involving zero. Rows occupy disjoint consecutive intervals of face values. Outcomes from unequal rows cancel in pairs.

## Question and prior work

[Dezső Bednay and Sándor Bozóki, *Constructions for Nontransitive Dice Sets* (2013), pp. 2, 6–7](https://eprints.sztaki.hu/7623/1/Bednay_15_2507773_ny.pdf#page=2) give the $7\bmod8$ case in Construction 7 and Proposition 10. They report examples for $11,19,59$ and seek a general construction for $3\bmod8$. [Bozóki (2014), §4](https://real.mtak.hu/62873/1/Bozoki-MiskolcMathNotes-2014.pdf) uses $p(p-1)/2$ faces per die.

The [Erdős–Moser majority bound](https://www.renyi.hu/~p_erdos/1964-22.pdf) already gives existence for sufficiently large primes. It represents an arbitrary tournament by $O(p/\log p)$ orders. If their number is even, all margins are at least two, so removing one order preserves every majority. Pairs of opposite orders then pad the odd count to $m$ when $p$ is sufficiently large. Small examples can use fewer faces, as illustrated by the five orders at $p=19$ in [Bachmeier et al., §6.1](https://pub.dss.in.tum.de/brandt-research/fewvoters-journal.pdf).

[SteefCoder’s construction](https://github.com/SteefCoder/nontransitive-dice/blob/42eb35998dff284a7852084a4422971bd167b7b9/tournaments/n-player/bb_direct.py#L15-L49) uses related translated keys for nonzero labels and two corrective rows. [YouhuaLi’s deletion experiments](https://github.com/YouhuaLi/Intransitive_dice/blob/3abdea39529a71c45368df983b60dcf1b535fe50/FACE_COUNTS.md#L160-L180) report finite checks through 331 and a prediction beyond that range. The reported shortcut has exceptions at 67 and 163. The proof here works directly with $m$ rows for every eligible prime and requires no table of exceptions.

Searches through 12 December 2026 UTC covered the original papers, citations, preprints, public code, mathematical forums and proof archives including the [reference catalogue](https://github.com/1337isnot1337/solved-conjectures/tree/080f6dbb8651f7b48dcdc600b2a7ac0d657a94d5). No earlier proof of a construction covering every requested prime surfaced. Some citing papers and search indexes were only partially accessible. Priority remains unconfirmed. The result gives a specified face count without asserting minimality or a common winning probability.

## Verification

[PaleyDice.paley_three_mod_eight](../../lean/PaleyMain.lean) states the requested residue class. The more general theorem in the same file is PaleyDice.paley_dice. Both prove a bijection between all labelled faces and the integer interval and count wins among all $m^2$ ordered pairs of rolls. The [row comparison](../../lean/PaleyRows.lean) and [conversion to dice](../../lean/PaleyBands.lean) are part of the proof. The impossibility at three is the elementary observation above.

The six modules passed a clean Lean 4.35.0 rebuild and kernel replay with 25 audited declarations. Only propositional extensionality, classical choice and quotient soundness occur in the reports. With [pinned dependencies](../../lean/README.md) installed, run from the repository root

    (cd lean && lake env python3 -B check.py PaleyMain)
    python3 -B results/paley-dice/verify.py
    python3 -B results/paley-dice/verify.py 11

The optional Python check constructs all 12 examples through 83, checks the label interval, and compares 36,836,448 ordered roll outcomes against the exact margins. Giving a prime prints its dice, one row per die with the label first. The general proof is independent of these checks.

AI systems developed the construction, wrote and formalized the proof, and independently checked the result.
