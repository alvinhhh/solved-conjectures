# Two smaller sides meeting in four points

Let $B$ be a 32-element subset of a binary eight-space. Suppose the
nonconstant Walsh magnitudes are in $\{0,8,16\}$. Write $S$ for the
set of frequencies with nonzero coefficient, including zero. A cut
of magnitude 16 has a smaller side of eight points.

**Theorem.** If two such smaller sides meet in four points and $S$
contains no linear three-space, then $B$ is affinely equivalent to
one of the two [affine-section examples](AFFINE.md) or to the
[split example](SPLIT.md).

We suppose no smaller side is affine, in view of the affine-section
theorem. There is a finite step, [the projection check](check_projection.py),
given in detail below. All Walsh transforms are unnormalized.

## The three sets of four

Every affine evaluation on $B$ has weight divisible by four. The
intersection of two has even size by taking their sum. In particular
every hyperplane section has point sum zero, by pairing its indicator
with all linear evaluations.

Use the two smaller-side indicators as labels in $J=\mathbf F_2^2$,
with other coordinates in a six-space $H$. The fiber $D$ at zero
has size 20 and the fibers $C_i$ at the three nonzero labels $i$
have size four. Their point sums in $H$ coincide, say at $v$, by
applying the preceding observation to each union of two fibers.
The argument applies to every choice of the two cuts.

Put $U=H/\langle v\rangle$ of dimension $n$. The images of the
$C_i$ are affine planes. This is immediate for $v=0$. Otherwise no
pair in a four-set can differ by its nonzero point sum, and its four
distinct images have sum zero. We may take these three planes to be
linear, denoted $P_i$, by adding to the $H$ coordinate an affine
function of the label. Its values on the three nonzero labels are
arbitrary. Write $f$ for the multiplicities of the image of $D$ in
$U$, and set
$$
 Q_i=P_i^\perp,\quad K=Q_1\cap Q_2\cap Q_3,\quad
 d(y)=\widehat f(y)/4,\qquad \ell(y)=\#\{i:y\in Q_i\}.
$$
Here $1,2,3$ denote the three nonzero labels, with $1+2=3$.
On frequencies annihilating $v$ we have
$$
 W(e,y)=4\left(d(y)+\sum_{i:y\in Q_i}(-1)^{e(i)}\right),
 \qquad e\in J^*.
$$
All four lifts over zero are supported, since $d(0)=5$. For any
$y\ne0$ at least one lift must vanish, or the label plane and that
fiber form a supported three-space. This gives the table.

| $\ell(y)$ | Possible $d(y)$ | Number of supported lifts in the same order |
|---:|---|---|
| 0 | 0 | 0 |
| 1 | $-1,1$ | $2,2$ |
| 2 | $-2,0,2$ | $3,2,3$ |
| 3 | $-3,1$ | $3,1$ |

## Two finite reductions

Under our hypotheses the following hold for **every** overlap of
four points.

1. $v\ne0$.
2. If the $P_i$ are not all equal, $f$ is an indicator.

Here is a reproducible proof of the finite step. If $n=6$, the
$P_i$ are distinct, since two equal planes would give an affine
smaller side. Then $f$ is an indicator. If $n=5$, test only the
case of unequal planes with at least one double point. In either
dimension $f$ has mass 20, and
$$
 \sum_y d(y)^2=2^{n-4}\sum_x f(x)^2 .
$$
Thus the required sum is 80 for $n=6$ and lies between 44 and 80
for $n=5$ in this test.

To reproduce [the check](check_projection.py), run
`python3 -IB check_projection.py` or `python3 -IBO check_projection.py`.
It uses these steps.

* Give each plane an ordered basis. The kernel of the resulting
  six-column map to $U$ determines those vectors up to a linear
  isomorphism of their span, which extends to the ambient space.
  The possible kernels in dimension six are exactly the subspaces
  disjoint off zero from the three coordinate two-spaces. Starting
  at zero, extend by every vector preserving this condition. The
  program checks that all 928 such subspaces occur exactly in the
  union of twelve disjoint orbits of the listed models under basis
  changes and permutations of the planes. Permutations are allowed
  since all permutations of nonzero labels are linear. Model 11
  alone needs dimension six. Models 0 through 2 have a repeated
  plane, and model 0 alone has all three equal.
* List the nonzero $y$ with $\ell(y)>0$ and assign $d(y)$ from
  the table, testing the remaining range of the sum of squares.
  Let $M_y\subseteq J^*$ consist of the supported lifts. Whenever
  $x,y,x+y$ are distinct and assigned, discard if there exist
  $t\ne0$ and $a,b$ in $J^*$ such that
  $$
  a+\langle t\rangle\subseteq M_x,\quad
  b+\langle t\rangle\subseteq M_y,\quad
  a+b+\langle t\rangle\subseteq M_{x+y}.
  $$
  Indeed $(t,0),(a,x),(b,y)$ generate a supported three-space.
* For each surviving assignment check
  $2^{2-n}\sum_y d(y)(-1)^{y(z)}$ at every $z$ for membership
  in $\{0,1\}$ or $\{0,1,2\}$ respectively. These values are
  exactly $f(z)$. Finally test for a supported three-space by
  checking each supported plane and all its other cosets in the
  frequencies annihilating $v$.

The following are the numbers after the sum-of-squares and
parallel-pair tests, followed by the numbers passing inversion.

| $n$ | Model indices | Before inversion | After inversion |
|---|---|---|---|
| 6 | 3 through 11 | 672, 672, 4464, 1024, 448, 192, 1088, 512, 1152 | all zero |
| 5 | 1 through 10 | 888, 232, 224, 224, 3032, 1936, 736, 576, 1248, 1216 | 16, 0, 12, 0, 0, 0, 0, 0, 0, 0 |

Each of the last 28 assignments has a supported three-space.
This proves both reductions.

## The lifts taking value one on $v$

Fix a splitting of $H$ into $U$ and the last bit along $v$. Call
frequencies evaluating to one on $v$ odd. Over each $P_i$ the last
bit of $C_i$ has odd weight. Thus its contribution at an odd
frequency, before the label sign, is $2\sigma_i(y)$ with
$\sigma_i(y)\in\{1,-1\}$ constant on cosets of $Q_i$. Set
$p(y)=\prod_i\sigma_i(y)$. Let $F$ on $U$ be the difference of
the two last-bit counts of $D$ and $g=\widehat F/2$. The four
coefficients over $y$ in the odd part are
$$
 2\left(g(y)+\sum_i(-1)^{e(i)}\sigma_i(y)\right).
$$
The sum of the three signs equals $3p(y)$ at a unique $e_y$,
and $-p(y)$ at the other three labels. Again a lift must vanish.
Thus
$$
 g(y)=p(y)(1-4\,1_X(y)),
$$
where $X$ is the set with three supported lifts. In particular
every nonzero odd coefficient has magnitude eight, and for
$y\in X$ the missing label is $e_y$, determined by
$(-1)^{e_y(i)}=p(y)\sigma_i(y)$.

We first treat planes that are not all equal. By the reductions,
$F$ has 20 nonzero entries, each of magnitude one. Parseval gives
$32+8|X|=8\cdot20$, so $|X|=16$.

**Translation rule.** If $\ell(h)=2$ and $d(h)=0$, then $X+h$
is the complement of $X$.

Suppose $y,y+h\in X$. In either of these three-element lift sets,
for any nonzero label direction $t$ there is just one supported
pair parallel to $t$. Their sum is the coset of $\langle t\rangle$
through $e_y+e_{y+h}$, since the two choices of the opposite coset
cancel modulo $\langle t\rangle$. Take $h\in Q_i\cap Q_j$ with
$k=i+j$, and let $t$ annihilate $k$. Then $(e_y+e_{y+h})(k)=0$,
since $\sigma_i\sigma_j$ is unchanged. At $h$ the supported even
pair is precisely $e(k)=0$. The parallel-pair test, now with two
odd fibers and an even one, gives the forbidden three-space.
This proves disjointness, hence the rule by the size of $X$.

### Eliminating the frequencies with two planes

Write $m=|K|$, let $L$ be the set with $\ell=2$, and put
$a=|\{h\in L:d(h)\ne0\}|$ and $c=|\{y:d(y)=-3\}|$.
Off zero we have $\sum\ell=21$ and $\sum d^2=40-25=15$.
The table gives
$$
                  2a+4c=|L|+m-4.                        \tag{1}
$$
Thus the translation rule applies at least $(|L|+4-m)/2$ times.
It cannot apply twice in one $K$-coset. Otherwise $X$ would be
invariant by a nonzero element of $K$, and so would $g$, since
$p$ is $K$-invariant. This would put the 20 points of the support
of $F$ in one 16-point hyperplane. Since $L$ is a union of
$K$-cosets, for $m=2$ or $4$ the lower bound exceeds $|L|/m$
whenever $L$ is nonempty.

If $m=1$, equation (1) gives $|L|\ge3$. Write $R$ for the image
of $D$ and $C(z)=|R\cap(R+z)|$. For every $h$ where the translation
rule applies and every nonzero $z$ with $h(z)=0$,
$$
 \sum_x F(x)F(x+z)=0 .
$$
Indeed $\widehat F(y)^2+\widehat F(y+h)^2=40$ is constant, so this
follows by inversion. The terms pair up, giving $4\mid C(z)$.
On the other hand, on nonzero frequencies $d(y)^2$ equals
$\ell(y)-2\,1_L(y)+4\,1_{L'}(y)$, where $L'$ consists of the $a$
active elements of $L$. Inverting $16d^2$ yields
$$
 C(z)=11+4\#\{i:z\in P_i\}
      -\sum_{y\in L}(-1)^{y(z)}+2\sum_{y\in L'}(-1)^{y(z)}.
$$
Subtracting $C(0)=20$ gives $C(z)\equiv 2\sum_{y\in L}y(z)\pmod4$.
Thus $\sum_{y\in L}y$ is in the line through each $h$ where the
rule applies. There are at least two such $h$, so the sum is zero.

This is impossible. The $P_i$ span five dimensions, so they are
distinct and at most one pair meets in a line. The set $L$ consists
of the nonzero parts of the three pair intersections of the $Q_i$,
disjoint because $K=0$ as a subspace. If one pair of the $P_i$
meets in a line these parts have sizes $3,1,1$, and the three
members of the first sum to zero, leaving two distinct points.
Otherwise all parts are singletons. Their sum cannot be zero either,
since all three translations would complement $X$.

### The last unequal case

We are left with $m=4$ and $L$ empty by (1), since $m\le4$ for
unequal planes. Hence $c=0$. Put $U_0=K^\perp$, a three-space.
The $P_i$ are three distinct planes in $U_0$, since a repeated
one would give $\ell=2$ somewhere. Off $K$ the support of $d$
consists of three $K$-cosets, one in each $Q_i$, with values
$\pm1$. On $K$ it is 1 away from zero.

By inversion on $U/U_0$, $R$ fills $U_0$ and has four points in
each other coset. On each of the three nonzero cosets of $K$ where
$d\ne0$ the signs are balanced: summing the coefficients over the
coset restricts to $U_0$, where $R$ is full. The four-point sets in
the other $U_0$-cosets are affine planes. Indeed, their Fourier
transforms on $U_0$ can have at most three nonconstant frequencies
by summing over $K$ with the corresponding character. Four points
that are not an affine plane form an affine basis in dimension three
and have four nonconstant coefficients of magnitude two, by
evaluating on $0$ and a basis.

The three frequencies in $K$ away from zero, with label lift zero,
have coefficient 16. Their smaller sides use pairs of the three
four-point sections of $D$ over the nonzero cosets of $U_0$.
Two such sides meet in the remaining selected section. Each of
these sections thus has nonzero point sum by the first finite
reduction. Its projection is an affine plane, so its point sum is
$v$. This says its four last bits have odd weight.

For a $K$-coset $y+K$, the intersection with $X$ now has odd size.
Indeed for any nonzero coset $u+U_0$, sum $g(y+\kappa)$ over
$\kappa\in K$ with signs $(-1)^{\kappa(u)}$. Summing by inversion
gives twice the signed Walsh sum of the four points of $R$ in
$u+U_0$ with signs $F$, hence $\pm4$ by the odd weight just proved.
On the other hand $p$ is constant on $y+K$, so the same sum is
$-4p(y)$ times the character sum on the selected elements of $X$.
Thus every coset meets $X$, and some meet it in three points
because $|X|=16$.

Fix such a coset $y+K$, and $h\in Q_i\setminus K$. Choose
$w\in X\cap(y+h+K)$ and vary $z$ over the three points in
$X\cap(y+K)$. The odd missing labels $e_z$ are identical, since
the $\sigma_j$ are constant on $K$-cosets. For at least one $z$
we have $d(z+w)=(-1)^{(e_z+e_w)(i)}$ by sign balance. Thus the
even pair over $z+w$ is the sum of the two odd pairs parallel
to the nonzero $t$ annihilating $i$. This gives a supported
three-space, ending the unequal case.

## Equal planes

Write $P$ for the common plane. Then $d$ vanishes off $K=P^\perp$,
so $f$ is constant on $P$-cosets. On the three-space $U/P$ these
multiplicities are $0,1,2$ and sum to five. Their transform is $d$
on $K$. Since it is always $1\bmod4$, the labels of multiplicity
one have sum zero. They cannot consist of zero alone, since the two
double labels and zero would have a common nonzero annihilator,
giving $d=5$ there. If there are three singles they are the nonzero
points of a plane. The double label must lie outside that plane for
the same reason. The functional vanishing on the plane and taking
value one on the double label, with label lift zero, isolates an
affine smaller side consisting of the full inverse image of that
double label in $H$. This was excluded.

There are therefore five singles. Their complement consists of the
three nonzero points of a plane. Modulo $P$ and $v$, the eight
occupied cells in $J\oplus(U/P)$ are
$$
 (j,0)\quad(j\in J),\qquad (0,w)\quad(w\in w_0+W),
$$
where $W$ is a plane and $w_0\notin W$. Thus the cell labels form
two affine planes with independent directions spanning an affine
five-space. Within either plane any pair of cells is the smaller
side of a cut of magnitude 16, by prescribing an affine function
on that plane and zero on the other. These prescriptions extend
because of the independent directions and the separating coordinate.
Every cell is an overlap of two such cuts and is a graph above $P$.
Its point sum is $v$ by the first finite reduction. The last bit
over each cell $a$ is therefore
$$
                q(z)+l_a(z)+c_a,\qquad q(z)=z_1z_2,\quad z\in P,
$$
where $l_a$ is linear and $c_a$ constant.

Fix a character $s$ on $P$. The odd contribution of a cell, ignoring
the frequency on the labels, is $2(-1)^{q(s+l_a)+c_a}$. On either
label plane these four signs must have odd weight of negatives.
Otherwise they are an affine character up to sign, with Walsh
magnitude four somewhere. The label frequencies on the two planes
can be chosen independently and the signs aligned using the
separating coordinate. This would give an odd coefficient larger
than eight, already ruled out.

For each label plane, summing the exponents over its four labels
gives one for every $s$. By the nondegenerate polar form of $q$,
$\sum l_a=0$ there. Thus $l_a$ is affine in the labels on each
plane and extends affinely to all labels. Translate $z$ by the
label-dependent vector corresponding to $l_a$ under that polar
form. This removes the linear term and leaves the constants
$c_a+q(l_a)$, of odd total on each plane. Subtracting a suitable
affine function of the labels from the last bit therefore makes
these constants $q$ in the two coordinates of each plane. The
result is exactly [the split example](SPLIT.md).
