# Every positive number of infinity-delta components at multiplicity three

[Compound sequences](../README.md) · [Proof](PROOF.md) · [Lean conclusion](../../../lean/TripleAnswer.lean) · [Finite checks](verify.py)

**✅ Fully Lean verified · Unrefereed · 15 December 2026 UTC**

## Classification question

Sogol Cyrusian, Alex Domat, Eric Ren and Mayla Ward point out the missing classification of infinity-delta sets for three-generated numerical semigroups at the end of [§3.7, p. 61 of their 2023 SDSU report](https://vadim.sdsu.edu/reu/2023-3.pdf#page=61). The comparison is with their [§2.2 support-length classification](https://vadim.sdsu.edu/reu/2023-3.pdf#page=7). This is a research direction. The answer here classifies all possible numbers of components already at multiplicity three and determines the large gaps for a broader range of triples. The general list of possible sets remains open.

The length of a factorization is its largest coordinate. For each element take the differences between consecutive distinct lengths, then take their union over the semigroup. A component is a maximal interval of consecutive integers in this union.

**Every positive component count occurs** with three minimal generators, the smallest equal to three. For one component use $\langle3,4,5\rangle$. For $n\ge2$ set $p=n+1$ and take
$$
\langle3,\ p^2+1,\ 2p^2-3p+2\rangle.
$$
The entire set is
$$
[1,p+1]\ \cup\ \bigcup_{j=1}^{p-2}[2+(p+1)j,\ p+1+pj].
$$

For any triple $\langle3,b,2b-3p\rangle$ with $p\ge3$, $b>3p$ and $3\nmid b$, the [occurrence test](../../../lean/TripleTransition.lean) determines exactly which elements have a prescribed gap $d>\max(p,b-p^2)$. In this range a gap occurs infinitely often exactly when $d=b-ph$ for some $1\le h<p$.

## Prior work and scope

The later paper of Cyrusian, Domat, O’Neill, Ponomarenko, Ren and Ward gives [large-element structure and periodicity in §2](https://arxiv.org/pdf/2503.12241v1#page=4) and [a two-interval family in Theorem 3.3](https://arxiv.org/pdf/2503.12241v1#page=9). That family includes the example here with $p=3$. The new component count uses the whole spectrum, including gaps that disappear at large elements. It does not decide the general set-realization question in that paper.

A targeted literature and repository search through 15 December 2026 UTC found no earlier arbitrary-component construction for these infinity lengths or equivalent full-fiber occurrence test. Citation coverage is incomplete.

## Verification

[TripleBlocks](../../../lean/TripleBlocks.lean) defines factorization weights, lengths, and consecutive gaps. [TripleFamily](../../../lean/TripleFamily.lean) includes irredundancy and cofiniteness. [TripleAnswer](../../../lean/TripleAnswer.lean) supplies nonempty intervals, a missing integer between successive intervals, and both directions of membership.

The Lean 4.35.0 replay audits 35 named declarations in six modules with only `propext`, `Classical.choice` and `Quot.sound` permitted. Run from the repository root

```sh
python3 -B results/compound-infinity-interval/components/verify.py
cd lean
lake exe cache get
lake env python3 -B check.py TripleAnswer
```

The finite checker compares direct enumeration with the occurrence test across 49,092 fibers for 97 parameter pairs. It includes examples with two through twelve components and checks the one-component example separately. The proof covers the infinite tails.
