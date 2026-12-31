# Smaller sides meeting in two points

Let $B$ consist of 32 points in a binary eight-space. Let $W$ be the
unnormalized Walsh transform of its indicator and $S$ its support.
Suppose every nonconstant magnitude is in $\{0,8,16\}$. A cut at
frequency $x$ with $|W(x)|=16$ has a smaller side $B_x$ of size eight.

**Theorem.** If two such sides meet in two points and no two meet in
four, then $S$ contains a linear three-space.

The [finite check](check_pair.py) below uses integer arithmetic in
five dimensions. It does not require a spectrum for $B$.

## The four sections

Suppose there is no supported three-space. Write $s_x$ for the sign
of a magnitude-16 coefficient. Expanding the smaller-side indicators
$(1-s_x(-1)^x)/2$ on $B$ gives, for distinct such frequencies,
$$
        |B_x\cap B_y|=s_xs_yW(x+y)/4.
$$
Thus the set of magnitude-16 frequencies is sum-free. In particular,
if two frequencies differ by a magnitude-16 frequency they cannot
both have magnitude 16.

Use the chosen smaller-side indicators as the two coordinates of a
label in $J=\mathbf F_2^2$. Write the four sections in the remaining
six-space $H$, in order $0,1,2,3$ with $3=1+2$, as
$$
             D,\quad C,\quad E,\quad \{0,v\}
             \quad\text{of sizes }18,6,6,2.
$$
Here we used a translation and $v\ne0$. The four point sums in $H$
are all $v$. Indeed every affine evaluation on $B$ has weight divisible
by four. The sum of two such evaluations shows their intersection
has even size. Pairing with each coordinate of $H$ shows that the
union of any two sections has point sum zero.

The four Walsh coefficients on the label plane are $32,16,16,8$.
Thus for each nonzero frequency on $H$, **at least one of its four
label lifts vanishes**. Otherwise this coset and the label plane
would furnish a supported three-space.

## Possible projections of the six-point sets

Project along $v$ onto $U=H/\langle v\rangle$ of dimension five.
Each projected six-point multiset has sum zero and multiplicities
at most two. Up to affine coordinates its possibilities are as
follows. Integers in this proof denote bit vectors, with independent
basis vectors $1,2,4,8,16$ and addition given by exclusive or.

| Affine dimension | Projected multiset |
|---:|---|
| 2 | $1,1,2,2,3,3$ |
| 3 | $0,0,4,5,6,7$ |
| 4 | $0,1,2,4,8,15$ |

Indeed three double points are affinely independent, and two doubles
would force the last two points to coincide. With one double, the
four singles are an affine plane missing the double point. With
six singles, a dependence of four points would force the other two
to coincide, so any five form an affine basis. Both normalizations
can be made with independent translations. Add an affine function
of the label to the $H$ coordinate, prescribing its values at the
three nonzero labels and leaving $\{0,v\}$ unchanged.

Write $f$ for the projected multiplicities of $D$, and for $y\in U^*$
write $a,b,c$ for half the Walsh sums of the projections of $D,C,E$
respectively. With $\epsilon_i=(-1)^{e(i)}$ at label frequency $e$,
the four coefficients over $y$ are
$$
            2(a+\epsilon_1 b+\epsilon_2 c+\epsilon_1\epsilon_2).
$$
For each nonzero $y$, both $b$ and $c$ have magnitude one or three by
the point-sum condition. Make a list of candidates for $a$ by setting
each lift in turn to zero, removing duplicates. Discard choices giving
a forbidden magnitude or two magnitude-16 lifts differing in the first
or second label bit. In particular when $b=c=3$, the only possibility
is $a=1$, giving 16 at $e=0$. Thus the directions of the two projected
six-point multisets together span dimension $r\ge4$. Otherwise,
on a plane in their common annihilator the three nonzero frequencies
lift at $e=0$ to magnitude 16, contradicting sum-freeness. We used
that both normalized affine spans contain zero.

## Finite reduction

Fix the dimensions $n\le m$ of the two models, interchanging the two
label coordinates if necessary. Embed their direction spaces into $U$.
The kernel of the sum map from the direct sum of those spaces determines
the pair of embeddings up to a common linear change of coordinates,
since an isomorphism of their images extends to $U$. The kernel is
the graph of an isomorphism between two $t$-dimensional subspaces,
where $t=n+m-r$. Choose a basis on each possible first subspace,
then all ordered independent $t$-tuples on the second side. This gives
$$
  \prod_{j=0}^{t-1}
     \frac{(2^n-2^j)(2^m-2^j)}{2^t-2^j}
$$
kernels. The program groups them by the linear maps preserving each
model up to translation and by exchange for equal dimensions. These
groups on the individual models have orders $6,24,720$, respectively,
as checked by looping over bases. For each orbit take one kernel, put
the first space on the first $n$ coordinates, and extend the second
map from its prescribed intersection by fresh coordinate directions.

There are at most two choices for $a(y)$ at each $y\ne0$, always of
magnitude one or three, as checked when generating the four lifts.
At zero take $a(0)=9$. For a choice at $y$ let $M_y\subseteq J^*$ be
its supported labels. Impose two tests on the choices.

* For any plane with nonzero points $x,y,x+y$, exclude the presence
  of $u+\langle t\rangle,\ w+\langle t\rangle,\ u+w+\langle t\rangle$
  in $M_x,M_y,M_{x+y}$ respectively, for any $u,w\in J^*$ and nonzero
  $t\in J^*$. The three generators $(0,t),(x,u),(y,w)$ would give a
  supported three-space, with the $U^*$ coordinate first.
* For any three-space $L\subset U^*$ exclude each of the 64 linear maps
  $l:L\to J^*$ if $l(y)\in M_y$ for every nonzero $y\in L$. Its graph
  would be a supported three-space.

For each of the 155 planes and 155 three-spaces the program tabulates
the allowed choices on its three or seven points. It assigns the 31
variables in increasing order, testing each prefix of each local
table as it goes. Projecting out an unassigned binary choice takes
the union over its two values, so this pruning cannot discard a valid
assignment. A dummy second choice, where needed to form the binary
tables, is never used by the search.

If $k$ nonzero frequencies have $|a(y)|=3$ and $f$ has $d$ double
points, Parseval gives
$$
          81+31+8k=8\sum_z f(z)^2=8(18+2d).
$$
Keep even $4\le k\le22$ and require
$$
                f(z)=\tfrac1{16}\sum_y a(y)(-1)^{y(z)}
                      \in\{0,1,2\}
$$
at all 32 points.

## Frequencies not annihilating $v$

Fix a splitting $H=U\oplus\langle v\rangle$. On these remaining
frequencies the pair $\{0,v\}$ cancels. In each projected multiset
double points cancel too. Each single contributes a sign, determined
by its last bit. In $C,E$ the number of negatives plus the number
of doubles is odd because the point sum is $v$. This leaves no
singles in dimension two, four signs of even parity in dimension
three, and six signs of odd parity in dimension four. Multiplication
by a character preserves parity, since the singles have sum zero.
Consequently each of the two signed transforms is $0$ or $\pm4$.

Let $Y,Z\subseteq U^*$ be the respective supports of these signed
transforms. Enumerate them using all the indicated sign choices.
Write $F$ for the signed indicator of the singles of $f$. The four
lifts are $\widehat F$ plus the two signed transforms with independent
signs. A zero lift is required at every $y\in U^*$, even $y=0$,
because the frequency on $H$ is nonzero. Hence
$$
 |\widehat F|\in\{0,4,8\},\qquad
 \{|\widehat F|=4\}=Y\mathbin{\triangle}Z,\qquad
 \{|\widehat F|=8\}\subseteq Y\cap Z.
$$

For each surviving $f$, greedily choose an affine basis of its single
points. By adding an affine function of $U$ to the last bit on all
sections, make $F$ positive on that basis. This preserves the projected
multiplicities, the last pair as a set, and the two allowed families of
signs. There are six basis points in each case, checked by forming
their difference span. Test every remaining choice of signs for $F$.

## Counts

Run `python3 -IB check_pair.py` or `python3 -IBO check_pair.py` with
Python 3.10 or newer. The columns count kernels, orbit representatives,
assignments passing the supported-subspace tests, and assignments
also passing the mass and inversion tests.

| $n,m,r$ | Kernels | Models | Assignments | Inverses |
|---|---:|---:|---:|---:|
| 2,2,4 | 1 | 1 | 48 | 0 |
| 2,3,4 | 21 | 2 | 288 | 0 |
| 2,3,5 | 1 | 1 | 171 | 0 |
| 2,4,4 | 210 | 2 | 256 | 0 |
| 2,4,5 | 45 | 1 | 336 | 0 |
| 3,3,4 | 294 | 4 | 15,080 | 0 |
| 3,3,5 | 49 | 3 | 4,881 | 0 |
| 3,4,4 | 2,520 | 2 | 4,128 | 0 |
| 3,4,5 | 1,470 | 4 | 11,648 | 1 |
| 4,4,4 | 20,160 | 3 | 20,828 | 0 |
| 4,4,5 | 37,800 | 2 | 15,686 | 49 |
| Total | 62,571 | 25 | 73,350 | 50 |

Of the 57,344 normalized sign assignments for those 50 projections,
21,276 have only the stated magnitudes. None satisfies the required
support conditions. Thus there is no counterexample.
