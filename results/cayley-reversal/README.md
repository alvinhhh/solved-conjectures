# A strict reversal in Cayley pattern avoidance

[Catalogue](../../README.md) · [Proof](PROOF.md) · [Lean](../../lean/CayleyAnswer.lean) · [Exact checks](verify.py)

**✅ Fully Lean verified · Unrefereed · 29 December 2026 UTC**

[Cliff Packman, p. 13](https://zenodo.org/records/25477663/files/Wilf_invariants_JCMCC_R1_updated.pdf#page=13) asks whether the smaller maximum among two equal-length patterns forces at least as many avoiding Cayley words at every length. The count includes every possible maximum of the host word.

**No.** For every $n\ge 33\,888$, the pattern $123123$ has strictly fewer avoiders than $111234$. Each repeated letter offers two copies that can force the first pattern. Assigning the copies to slots bounds the proportion of successful orders by an exponentially decreasing function of the number of repeated letters. Words in which each letter occurs at most twice always avoid the second pattern. The continuous proof also determines both exponential rates after division by $n!$. It does not locate the first reversal.

## Earlier work

The original [Conjecture 8.8](https://ajc.maths.uq.edu.au/download/94/ajc_v94_p267.pdf#page=30) allows equality between pattern maxima. [Ma and Zhang](https://zenodo.org/records/25506103/files/note-v3.pdf#page=3) give equal-maximum examples and distinguish the strict question. [TrureTuring](https://www.trureturing.org/research/cerbai-et-al-2026-cayley-maximum-avoidance/) also treats the fixed-host-maximum interpretation. Packman proves the comparison one letter beyond the pattern length. The reversal here concerns strictly different pattern maxima and the unrestricted total. No historical priority is claimed.

## Verification

The [finite proof](GENERAL.md) uses 32 slots. For each fixed slot assignment,
sorting the positions permutes the set of all Cayley words. Counting in the
opposite order bounds the number of successful assignments for each word.
This gives a finite alternative to the [continuous argument](PROOF.md).

[`CayleyAvoid.strict_reversal`](../../lean/CayleyAnswer.lean) compares the
actual [avoidance sets](../../lean/CayleyWords.lean) at every length in
the stated range. Lean numbers letters from zero. Adding one to every
letter restores the source convention and preserves all comparisons.
The proof includes the [slot count](../../lean/CayleyAverage.lean), the
[recurrence](../../lean/CayleyWeights.lean) and both normalized bounds.
The additional limiting rates in the continuous proof are proved in writing.

From the repository root, with the [pinned Lean setup](../../lean/README.md),
run

```sh
(cd lean && lake env python3 -B check.py CayleyAnswer)
python3 -IB results/cayley-reversal/verify.py
python3 -IBO results/cayley-reversal/verify.py
```

The independent Python checks cover the constants in both arguments,
the encoding on 6,561 small sequences and the doubleton sums through
length six.
