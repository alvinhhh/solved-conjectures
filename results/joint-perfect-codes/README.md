# Joint perfect codes with positive detection width

**✅ Fully Lean verified · Unrefereed · 15 December 2026 UTC**

[Proof](PROOF.md) · [Original paper](https://arxiv.org/pdf/2611.18156) · [Classification](../../lean/JointAnswer.lean) · [Finite check](verify.py)

Yulin Chen and Raymond W. Yeung, *Hamming and Johnson-Type Bounds for Joint Error Correction and Detection* (2026), §VII, ask for joint perfect codes beyond the binary repetition examples of Theorem 4.3.

**There are none up to equivalence when $c'\ge1$.** The alphabet must be binary and the code must consist of two complementary words of length $2c+c'+1$. Independent symbol relabellings turn that pair into the all-zero and all-one words. We use the paper's convention of at least two codewords. The number $c$ of corrected errors may be zero.

At equality the next $c'$ layers outside every correction ball form one common ring. Each edge from distance $c$ to $c+1$ must decrease the distance to every other codeword. One can take this edge in any coordinate and choose any replacement symbol. That leaves room for just one alternative symbol and one other codeword.

## Relation to earlier work

The ball criterion, bound, partition and examples are Chen and Yeung's Theorems 3.4 and 3.6, Lemma 4.1 and Theorem 4.3. The classification also has a short route via [Dawson and Wu (1997), Theorems 1–2](https://ajc.maths.uq.edu.au/pdf/16/ocr-ajc-v16-p239.pdf#page=3). Restrict two coincident rings to a binary cube through the two centers. Their difference is a nonzero period of a symmetric Boolean function supported on weights $c+1,\ldots,c+c'$, strictly between 0 and $n$ since the centers are farther apart than $c+c'$. A nonlinear such function can have only the all-ones nonzero period. The only affine possibility is parity at $n=2,c=0,c'=1$, with the same conclusion. Thus the centers differ everywhere. With a third symbol, permuting it with one symbol of the second center in just one coordinate while fixing the first would give two equal rings at distance one, a contradiction. The direct proof here needs no Boolean-function theory.

A search through 15 December 2026 of papers, preprints, public proof repositories and research deposits found no explicit answer to the joint-code question. This is a short application of the common-ring observation. Priority remains uncertain.

## Verification

[JointVolume](../../lean/JointVolume.lean) counts each shell and ball for an arbitrary finite alphabet and coordinate set. [JointCover](../../lean/JointCover.lean) defines the disjoint-ball requirement and the exact binomial equality and proves the common-ring assertion. [JointEdge](../../lean/JointEdge.lean) proves that every replacement must match the other center. [JointAnswer](../../lean/JointAnswer.lean) proves both directions of `JointCode.classification`, including the code's exact cardinality and length. The hypotheses use the paper's equivalent disjoint-ball formulation.

The independent finite check enumerates all nontrivial subsets for binary lengths 1–4 and ternary and quaternary length 2, with $c'\ge1$ and $c+c'\le n$. It finds 22 equalities in 854,769 tests and checks a width-zero Hamming code and a translated repetition code. The proof does not depend on these finite cases.

From the repository root with the [pinned setup](../../lean/README.md), run

```sh
python3 -IB results/joint-perfect-codes/verify.py
cd lean
lake exe cache get
lake env python3 -B check.py JointAnswer
```
