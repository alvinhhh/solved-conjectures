# Exceptional binary tiles in dimension nine

[Catalogue](../../README.md) · [Proof](PROOF.md) · [Enumeration](COUNT.md) · [Formal scope](FORMAL.md)

**🟢 Partial Lean with computer-assisted proof · Unrefereed · 29 December 2026 UTC**

There are **723 affine classes** of 64-point tiles in the binary
nine-dimensional space with no subspace tiling complement. After
normalization they all have **the same 512 complements and the same
64 spectra**. Every spectrum has Wiener norm $15/8$.
This answers [Ferguson and Iosevich, Question 10.3](https://arxiv.org/pdf/2610.42005v1#page=23).

Write $H=\mathbf F_2^6$, $Y=\mathbf F_2^3$ and
$C=\{0,e_1,\ldots,e_6,\mathbf1\}$. The complements are the translates
of $C\times\{0\}$ and the spectra are the sets $(C+a)\times Y$ for
$a\in H$. The [proof](PROOF.md) describes the domains as eight
affine three-spaces, one per label in $Y$. It gives a criterion for
affine equivalence without enumeration. The key inequality is
$8k\ge10k$, where $k$ counts the missing points of an occupied
vertical fibre of a spectrum.

The layer description builds on [Lin, Propositions 7.2 and 7.3](https://aixiv.online/pdf/2611.03171#page=14).
Ferguson and Iosevich give the two families in their Appendix A
for examples satisfying a condition on all missing differences,
including [Goyal's example](https://github.com/dvgyl/math-and-theory/tree/main/papers/mathematics/binary-spectral-tile).
Of the 723 classes, 477 have additional missing differences.
The incidence argument works for those classes as well.
[Two short consequences](REMARKS.md) prove that the domains have
no nonzero periods and give a direct dimension-eight reduction.

[Counting the covers by hand](COVERS.md) gives an independent
derivation of the number of direction tuples. [The flat theorem](FLATS.md)
identifies all sixteen-point affine subspaces contained in a domain.
[Explicit coordinate maps](EXAMPLES.md) locate the examples of
Ferguson and Iosevich and of Goyal in the list.

## Verification

[`KleinTile.spectrum_iff`](../../lean/KleinTileAnswer.lean) proves the
spectrum classification in both directions under the [geometry and
character identities](FORMAL.md). The reduction to layers, the verification
of those hypotheses over the binary field, the complement classification
and the norm calculation are in the written proof. The count of affine
classes uses two independent programs.

From the repository root, with Python 3.10 or newer and the
[pinned Lean setup](../../lean/README.md), run

```sh
(cd lean && lake env python3 -B check.py KleinTileAnswer)
python3 -IB results/exceptional-binary-tiles/verify.py
python3 -IBO results/exceptional-binary-tiles/verify.py
```

To inspect the two counts and the checks on representatives separately,
run these commands in this directory.

```sh
python3 -IB classify.py
python3 -IB dual_count.py
python3 -IB classify.py --list | python3 -IB profiles.py
python3 -IB classify.py --list | python3 -IB flats.py
```

[Direct enumeration](classify.py) gives a representative and affine
stabilizer order for each class with `--list`. Its generator table
uses six-bit basis vectors. Each class line lists eight generator
indices, then eight six-bit offsets, in label order from 0 to 7.
[Dual enumeration](dual_count.py) counts fixed points by binary
matrix rank in a different model of the space. Both methods give
44 classes with six distinct directions, 242 with seven and 437
with eight. [The profile check](profiles.py) reconstructs the 723
sets and measures their missing differences and periods.
[The flat check](flats.py) counts four-flats and affine sections
directly in the point sets and verifies the two coordinate maps.

[The count](COUNT.md) explains orbit sizes, stabilizers and how
many distinct domains share a fixed pair of families. The
[Lean arguments](FORMAL.md) concern the structural theorem.
The orbit counts use the supplied programs.
