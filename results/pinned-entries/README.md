# Four pinned entries in a Latin square of order twenty

[Catalogue](../../README.md) · [Construction](PROOF.md) · [Lean](../../lean/PinnedTwenty.lean) · [Exact checks](verify_all.py)

**✅ Fully Lean verified · Unrefereed · 26 December 2026 UTC**

The formal result concerns the order-20 answer.

A transversal of a Latin square picks one cell in every row and column and uses each symbol once. A cell is pinned if the square has a transversal and every transversal contains that cell. [Ghafari and Wanless, §4, page 16](https://arxiv.org/pdf/2412.12466v1#page=16) ask whether the $\lfloor n/6\rfloor$ pinned entries in their even-order construction can be exceeded.

**Yes.** At order 20 the four cells $(5,7),(6,8),(7,5),(8,6)$ are pinned, and $\lfloor20/6\rfloor=3$. Coordinates start at zero. The square is the single width-10 construction in [the proof](PROOF.md). It changes six rows of cyclic addition. A transversal takes columns

~~~text
1 3 0 2 4 7 8 5 6 10 9 12 15 13 17 19 14 16 11 18
~~~

in increasing row order. Write the symbol at $(r,c)$ as $r+c+D(r,c)$ modulo 20. On any transversal the displacements sum to 10 modulo 20. Row minima sum to $-9$ and row maxima to 10, forcing equality with every row maximum. Four rows have a unique maximizing column.

The argument uses the [displacement observation of Ghafari and Wanless](https://arxiv.org/pdf/2607.17547v2#page=6). Their [later Conjecture 3](https://arxiv.org/html/2607.17547v2#S1) concerns pairwise intersections with no common cell.

## Further bounds

The following extensions have written proofs and finite checks.

* [Short bands](PROOF.md) give at least $4a+7b$ pins at every positive order $20a+34b$ for nonnegative integers $a,b$.
* [Long bands](UNIVERSAL.md), [shorter end intervals](SHARPER.md) and [small certificates](FINITE.md) give at least $\lfloor n/4\rfloor-2$ pins for every even $n\ge16$ and at least $\lceil n/5\rceil$ for every even $n\ge28$.
* Under the two displacement bounds, the [unique row maximum test](METHOD-BOUND.md) certifies at most $\lfloor(n-2)/4\rfloor$ cells directly. The long bands attain this for $n\equiv4\pmod{24}$ from 28 onward. Other cells may also be pinned. The general maximum remains open.

A search of the original and revised articles, citing papers and public solutions through 26 December 2026 UTC located no earlier example exceeding the stated bound. The question of historical priority remains open.

## Verification

[Pinning by row maxima](../../lean/PinnedCore.lean) gives the general finite argument. In [the order-20 proof](../../lean/PinnedTwenty.lean), `LatinPin.more_than_sixth` verifies the Latin property, existence of a transversal, and the four simultaneous pins. The two modules use only `propext`, `Classical.choice` and `Quot.sound`.

From the repository root run

~~~sh
(cd lean && lake env python3 -B check.py PinnedTwenty)
python3 -B results/pinned-entries/verify.py
python3 -B results/pinned-entries/verify_all.py
~~~

The first Python script checks the short bands. The second uses the displayed tables, the [finite certificates](exceptions.json) and the construction formulas. It checks every even order from 16 through 346 in full, 72 representative long bands and the parameter counts through order 499998. The proofs explain why the constructions continue beyond the tested orders.
