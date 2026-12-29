# From the geometry to the sign matrix

The [final module](../../lean/KleinTileAnswer.lean) proves
`KleinTile.spectrum_iff`. Given the horizontal geometry, the
eight covering layers with their offsets, and the elementary sign
identities described below, a 64-element frequency set gives an
orthogonal matrix **if and only if** it is the product of a circuit
translate with the entire vertical frequency set.

The following checks explain how the abstract hypotheses hold in
the [binary problem](PROOF.md). They are written mathematics.

## Horizontal geometry

Use $V=H$, $I$ the set of generators and
$P.\mathrm{eval}(s,x)=(-1)^{\beta(s,x)}$. The pairing is bilinear
and $V$ has exponent two. Each block contains zero and its seven
other members lie in $Z$. Summing over the block gives 8 on the
block and zero elsewhere because the block is its own polar
orthogonal. Off the block, translation by a block element with
negative sign negates the sum.

Here is a direct check of the two incidence numbers in
[the geometry record](../../lean/KleinTileTable.lean). Represent
$H$ by even subsets of eight vertices modulo complementation, as
in the proof. A bijection of the vertices with $\mathbf F_2^3$
gives a generator consisting of zero and the seven complementary
pairs of affine planes. Addition is symmetric difference. Conversely,
take a basis of any generator and choose four-subset representatives
for its three members. Label each vertex by its three membership
bits. Every nonzero linear combination of the bits is one on four
vertices, so all the nontrivial Fourier coefficients of the label
multiplicity function vanish. Its total is eight, making each
multiplicity one. Thus the labels form a bijection, and the plane
pairs recover the given generator.

Two labelings give the same generator just when the change of
labels preserves affine planes. Such a permutation, translated to
fix zero, preserves $x+y$ as the fourth point completing the plane
through $0,x,y$ for distinct nonzero $x,y$. The other cases of
additivity are immediate. This gives $8!/1344=30$ generators.
By transitivity on four-subsets each singular point lies in
$30\cdot7/35=6$ of them.

The [circuit conditions](../../lean/KleinTileEdges.lean) say that
$C$ has eight vertices, that each nonzero nonsingular vector is an
edge sum, and that edges whose sum avoids $Z$ must meet. These
follow from the same even-subset representation. A pair is
nonsingular and a four-subset is singular.

## The matrix

[The stack](../../lean/KleinTileMatrix.lean) specifies a generator
$U_y$ and an arbitrary $b_y$ for each of the eight labels, with
the $U_y$ covering $Z$. The vertical signs are
$(-1)^{t\cdot y}$. For a frequency set $S$ in polar coordinates,
rows $(y,u)$ with $u\in U_y$ and columns $(v,t)\in S$ have entries
$$
 (-1)^{\beta(v,b_y+u)+t\cdot y}.
$$
The formal predicate requires $|S|=64$ and cancellation of products
for distinct rows and for distinct columns. In the application
either orthogonality condition implies the other because the
matrix is square with nonzero equal row and column norms.

* [Row products](../../lean/KleinTileRows.lean) give total horizontal
  multiplicity eight on every coset of every generator.
* [Column products](../../lean/KleinTileColumns.lean) show that
  if $v$ and $v+z$ both have positive multiplicity and $z\in Z$,
  then at least two layer directions contain $z$.
  [Double counting](../../lean/KleinTileIncidence.lean) forces all
  occupied multiplicities to be eight.
* [Full fibres](../../lean/KleinTileFibres.lean) make the frequency
  set a product. Its horizontal factor avoids $Z$ in its differences.
  [The star argument](../../lean/KleinTileStar.lean) identifies
  that factor as a translate of $C$.

This forward implication uses no character sum hypothesis on $C$.
For [the converse](../../lean/KleinTileProducts.lean) the
[additional identities](../../lean/KleinTileSynthesis.lean) say
that differences of $C$ avoid $Z$, that the sign sums on $C$
vanish at $Z$, that blocks are closed under addition, and that
the vertical sign table has orthogonal rows and columns. The sign
sums follow from $JZ=Z$ and the displayed formula for $W_C$ in
the proof. The vertical sums vanish by pairing opposite signs.
The formal argument derives both matrix conditions for every
product from these facts.

Returning from polar labels to ordinary frequencies sends $v$ to
$Jv$. Since $JC=C+\mathbf1$, this preserves the family of
translates. The reduction from arbitrary tiles to stacks, recovery
of complements and the norm calculation are in the written proof.
The [finite enumerations](COUNT.md) are separate from Lean.
