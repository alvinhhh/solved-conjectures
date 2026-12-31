# Can a lattice quotient increase the longest pop-stack orbit?

[Catalogue](../../README.md) · [Proof](PROOF.md) · [Lean theorem](../../lean/PopLattice.lean)

**✅ Fully Lean verified · Unrefereed · 31 December 2026 UTC**

**Yes.** The longest orbit has four elements in a ten-element lattice
and five in its eight-element quotient. Collapsing two pairs changes
the meet of the lower covers. The new orbit descends through a longer chain.

[Emily Barnard, Colin Defant and Eric J. Hanson, Question 10.5, p. 43](https://arxiv.org/pdf/2312.03959v1#page=43)
asks this for every quotient of a finite lattice. The same question appears
in [FPSAC 2024, Article 30, Question 3, p. 11](https://www.mat.univie.ac.at/~slc/wpapers/FPSAC2024/30.pdf#page=11).
The authors' upper bound by the Coxeter number concerns quotients of weak
order. The unrestricted question allows the two lattices constructed here.
We found no earlier resolution in the sources checked. The question numbers
refer to the linked versions. We could verify only the abstract of the
[later journal version](https://doi.org/10.4153/S0008414X26102648).

## Verification

[PopExample.counterexample](../../lean/PopLattice.lean) proves both lattice
laws, surjectivity, preservation of both operations, the definition of pop
using all lower covers, and the two exact orbit maxima. [PopOrbit.of_table](../../lean/PopOrbit.lean)
proves that the finite orbit tables represent **all** natural-number iterates.
Run `lake env python3 check.py PopLattice` from `lean`. The independent
[Python check](verify.py) starts from the lower covers. Run
`python3 -IB verify.py` in this directory.

The [additional results](PROOF.md#arbitrarily-large-gaps) have written proofs.
An increase is impossible below a domain maximum of four. At four the quotient
maximum is unbounded, even with at most two elements per fiber.
