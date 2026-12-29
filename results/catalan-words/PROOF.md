# Descent bijections for Catalan words

[Baril, Kirgizov and Vajnovszki, §4](https://kirgizov.link/publications/bkv.pdf#page=15) ask for constructive bijections explaining three equidistributions already proved in [their paper](https://doi.org/10.1016/j.disc.2018.06.001). For every length $n\ge0$ and descent number $d\ge0$, the maps below give the following three equivalences of avoidance classes with these statistics fixed.

| Pair | Construction | Further information |
|---|---|---|
| 101 and 120 | Transfer the final zeros at each first return | The path of the 120-avoider records the content and descent bottoms of the 101-avoider |
| 001 and 012 | Encode a composition by its cuts | This is a recoding of the map by Baril, González and Ramírez |
| 102 and 201 | [Move complete alternating pairs](CONTENT.md) | Preserve ordered run lengths separately at each letter and all descent bottoms |

A second [constructive question](https://jl.baril.u-bourgogne.fr/BGR.pdf#page=10), of Baril, González and Ramírez, concerns the last letter of the 120-avoider. [The path construction](PEAKS.md) answers it with the precise shift of one and records every descent position. We make no claim of priority for the enumerations or the maps. The 102/201 construction corrects a case of an earlier auxiliary rule, as detailed [here](CONTENT.md#related-construction).

## First returns

A nonempty Catalan word is a sequence of nonnegative integers starting at zero, with each letter at most one more than its predecessor. The empty word is allowed. Patterns are classical subsequences at arbitrary increasing positions, with strict inequalities and ties preserved. A descent is a strict decrease at adjacent positions.

Every nonempty word has a unique decomposition $0u^+v$, with $u,v$ Catalan and $u^+$ obtained by raising every letter by one. The suffix $v$ starts at the first return to zero, or is empty if there is none. The initial positive block starts at 1 if it exists, so subtracting one from it gives $u$. The decomposition adds one descent beyond those within $u$ and $v$ precisely when both are nonempty. We use the first-return descriptions from the original paper and include the crossing arguments for clarity.

## From 101 to 120

For 101, both parts must avoid 101, and either $u$ is empty or $v$ consists only of zeros. Indeed, if $u$ is nonempty and $v$ contains a positive letter, the first 1 in $u^+$ followed by the first 0 and first 1 in $v$ gives 101. Conversely, a suffix of zeros cannot supply the repeated positive high endpoint of a crossing occurrence. The initial 0 cannot be its first high endpoint either.

For 120, both parts must avoid 120, and either $v$ is empty or $u$ consists only of zeros. A positive value in $u$ forces a 1 before a 2 in $u^+$, forbidden when followed by the first zero in $v$. For sufficiency consider the form $01^h v$. A crossing occurrence must start at a prefix 1, use a letter at least 2 in $v$, and end at a 0 there. But $v$ already contains a 1 before that larger value and hence an internal occurrence.

Set $F(\varnothing)=\varnothing$. In the following table the third case has $h\ge1$. The second and third cases require $u$ nonempty.

| Source | Image |
|---|---|
| $0v$ with empty left part | $0F(v)$ |
| $0u^+$ | $0F(u)^+$ |
| $0u^+0^h$ | $01^hF(u)$ |

Every recursive argument is shorter. In each row the output satisfies the 120 criterion. To invert, decompose the image at its first return. Empty left part means row one. A nonempty left part with empty right part means row two. Otherwise the left part consists of $h$ zeros and the right part is the recursive image in row three. Reverse the row and recursively invert that image. This proves both identities by induction. Each of the first two rows adds one letter and no descent. The third adds $1+h$ letters and one descent on each side. For instance $01200$ goes to $01101$.

### What the Dyck path records

Let $w$ be a nonempty 101-avoider and $v=F(w)$. Write the [path of $v$](PEAKS.md) as $U^{a_1}D^{b_1}\cdots U^{a_p}D^{b_p}$. At each level $i=0,\ldots,p-1$,
$$
 \#\{\text{letters }i\text{ in }w\}=a_{i+1},\qquad
 \#\{\text{descents ending at }i\text{ in }w\}=\mathbf1_{\{a_{i+1}>b_{i+1}\}}.
$$
No other level occurs. To see this, group the operations as in the path construction. An internal block $E^tW$ or $E^tR_h$ inverts to $0^{t+1}u^+0^h$ with $h=0$ for $W$. This contributes $t+1+h$ zeros and a descent to zero exactly when $h>0$. Every level of $u$ increases by one. The last block gives a constant word of length $s+1$, with no descent. In particular
$$
 \max(w)=p-1=\operatorname{last}(v)+d.
$$

## From 001 to 012

A nonempty 001-avoider is uniquely
$$
  01\cdots m\, m^{a_m}(m-1)^{a_{m-1}}\cdots 0^{a_0}
$$
where the first part lists $0,\ldots,m$ once each and every $a_i\ge0$. Before the first copy of the maximum, every smaller value must appear, and none can appear twice there. Any rise later would give 001 using the earlier copy of the lower letter. Conversely, a second occurrence in the displayed form has no larger letter after it.

Map this word to
$$
  01^{a_0}\,01^{a_1}\cdots 01^{a_m}.
$$
These are exactly binary words beginning at 0, hence exactly the nonempty 012-avoiders. Invert by cutting before each zero. The empty word corresponds to itself. The length is unchanged. Every $i<m$ with $a_i>0$ contributes one descent in the decreasing suffix or at its start, and exactly one 10 transition in the image. Thus this is the required second bijection. For instance $012200$ goes to $011001$.

This map is exactly the composition bijection $\psi$ of [Baril, González and Ramírez, §4.2](https://jl.baril.u-bourgogne.fr/BGR.pdf#page=6) followed by the standard cut encoding. Encode a composition of $n$ by the length-$n$ binary word starting with zero and having ones at the proper partial sums, with positions indexed from zero. Increasing the first part prepends a zero to this encoding. Increasing it and then prepending $h$ unit parts prefixes $01^h$. These are precisely the two cases of the recursion $H(0u^+0^h)=01^hH(u)$, with $H(\varnothing)=\varnothing$ and the all-zero word $0^n$ mapping to $01^{n-1}$ for $n>0$.

## Verification

The Lean definitions use natural-number lists and literal subsequences of length three. A non-decreasing Dyck path is represented by its successive positive up- and down-run lengths. The [path proof](PEAKS.md) explains why the inequalities in the run representation give exactly the required paths.

* [CatalanMain](../../lean/CatalanMain.lean) provides the three equivalences in `CatalanReturn.descent_bijections` and the preservation laws in `moveRuns_spec`. [CatalanPairs](../../lean/CatalanPairs.lean) implements the first two maps by recursive first returns.
* [CatalanCount](../../lean/CatalanCount.lean) proves the content and descent-bottom product in `CatalanReturn.joint_card` for both classes. The final sum after forgetting content in [the note](CONTENT.md) is a separate written consequence.
* [CatalanPaths](../../lean/CatalanPaths.lean) gives `CatalanPeaks.last_bijection`, `last_descent_bijection` and the size-one obstruction `no_unshifted_one`.
* [CatalanLevels](../../lean/CatalanLevels.lean) proves the level-by-level correspondence in `path_census_101` and the range of letters in `levels_101`.
* [CatalanPeakPositions](../../lean/CatalanPeakPositions.lean) identifies all descent positions with the cumulative ascent lengths at nonweak peaks in `descentPositions_pathOf`.
* [CatalanPeakProduct](../../lean/CatalanPeakProduct.lean) proves the joint counts for paths and words in `path_count` and `word_count`.

The standard-library checkers [verify.py](verify.py) and [peaks.py](peaks.py) enumerate all Catalan words and Dyck paths up to size ten, respectively. Run both from this directory with Python 3.

```sh
python3 -O -B verify.py
python3 -O -B peaks.py
```
