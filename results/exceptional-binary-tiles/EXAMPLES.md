# Locating the two examples

The class numbers below refer to the output of
`python3 -IB classify.py --list`. The two domains are $E$
from [Ferguson and Iosevich, (2.3) and Table 1](https://arxiv.org/pdf/2610.42005v1#page=4)
and $E_G$ from [Goyal](https://github.com/dvgyl/math-and-theory/tree/main/papers/mathematics/binary-spectral-tile)
as recorded in [their Table 2](https://arxiv.org/pdf/2610.42005v1#page=26).

For each domain the affine map
$$
 (x,y)\longmapsto(Px,By+t)
$$
sends the domain to the indicated representative. Columns are
listed in increasing order of bit significance. Addition of the
integer labels is bitwise exclusive or.

| Domain | Class | Columns of $P$ | Columns of $B$ | $t$ | Stabilizer order | Four-flats |
|---|---:|---|---|---:|---:|---:|
| $E$ | 274 | 2, 63, 16, 1, 8, 32 | 4, 3, 2 | 1 | 16 | 2 |
| $E_G$ | 208 | 2, 16, 63, 32, 4, 1 | 7, 2, 6 | 7 | 32 | 1 |

Both $P$ permute $C$, and the columns of each $B$ are independent.
The following direction words in label order $0,\ldots,7$ use
the zero-based generator indices printed at the end of the list.
All offsets are zero.

| Domain | Original directions | Image directions |
|---|---|---|
| $E$ | 5, 10, 26, 19, 29, 12, 5, 19 | 0, 0, 3, 7, 14, 23, 14, 25 |
| $E_G$ | 8, 3, 22, 15, 3, 7, 25, 11 | 0, 0, 3, 14, 4, 25, 7, 23 |

For instance $P$ for $E$ sends the first source basis $(7,28,42)$
to $(45,25,30)$, which spans generator 0 with basis $(7,25,42)$.
The image label is 1. The other rows are checked in the same way.
[The four-flat theorem](FLATS.md) distinguishes these two classes
directly by their contained sixteen-point affine subspaces.
