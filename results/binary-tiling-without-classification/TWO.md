# Two disjoint small sides

Let $B$ be a 32-point set in a binary eight-space. Suppose all
nonconstant Walsh coefficients have magnitude zero, eight or sixteen.
Suppose exactly two have magnitude sixteen, and their smaller sides
are disjoint. Then the support of $W_B$ contains a linear three-space.

## A triangle criterion

Use the two cuts as coordinates. The two smaller sides $C_0,C_1$
of size eight and the remaining $D$ of size sixteen have labels
$e_0,e_1,0$ in a two-space, with common remaining coordinate space
$H$ of dimension six. Each part can be isolated by an affine
functional. By the even-intersection argument in [the four-section
case](FOUR.md), their point sums are zero. Their coefficients at
$y\in H^*$ are therefore divisible by four. Write these coefficients
as $c_0(y),c_1(y),d(y)$. At $y\ne0$ all signed sums, up to overall
sign, have magnitude zero or eight. The list of magnitudes is zero,
a single eight, or a pair of fours. Call the last two types singles
and pairs. The two independent label frequencies are supported, but
their sum is not.

For $E=C_0,C_1,D$ the indicator of coefficient magnitude four is
the quadratic $Q_E(y)$ given by half the evaluation weight modulo two.
Indeed the weight is even and its half has the parity of the number
of pairs of ones. Write $Q_0,Q_1,Q$ respectively. The possible lists
show that
$$
                       Q=Q_0+Q_1.
$$
In particular $Q=1$ marks exactly the pairs using $D$. Color such
a point by which $C_i$ is paired with $D$.

The following two kinds of triangle $y,z,y+z$ of nonzero frequencies
suffice.

* The triangle consists of singles and points of one color, with
  at least one single.
* All three points have one color and
  $d(y)d(z)d(y+z)>0$.

Indeed, for color $i$ take the other label functional as one generator
and choose label lifts of $y,z$ as the other two. Each single works
with any lift. A point of color $i$ requires that the lift's $i$th
bit make the two signed contributions agree. Any two of the resulting
three equations are independent. If all three occur, the signs on
$C_i$ multiply to $+1$ since otherwise a section of its eight points
would have size $(8-4-4-4)/4=-1$. Thus the stated sign condition on
$D$ suffices. For three singles take either label generator.

Assume neither kind of triangle occurs. If either small slice spans
affinely at most five dimensions in $H$, its nonzero difference
annihilators are singles. A plane of such annihilators would finish
the proof. Hence both small slices have affine dimension five or six.
In dimension five there is exactly one such single, say $s_i$.

We will use these elementary facts about the quadratic indicators.
A quadratic $q$ on a binary $m$-space with $q(0)=0$ has signed sum
whose square is $2^m\sum_{x\in R}(-1)^{q(x)}$, where $R$ is the
radical of the polar form. This follows by grouping terms of the
square by the difference. The sum on $R$ is zero or $|R|$.
The same calculation applies to any affine restriction up to its
constant. Parseval for $C_i$ gives
$64\cdot8=64(1+\delta_i)+16|\{Q_i=1\}|$, where $\delta_i$ is one
in dimension five and zero in dimension six. Thus the polar radical
of $Q_i$ has dimension two or zero respectively. When present, $s_i$
belongs to the radical since translation by $s_i$ preserves all
magnitudes.

## Excluding singles on the large slice

For any single $r$, let $\ell_i$ be the polar linear form of $Q_i$
against $r$. All three quadratics vanish at $r$. Therefore translation
by $r$ adds $\ell_i$ to $Q_i$ and adds $\ell_0+\ell_1$ to $Q$.
We have
$$
                  Q=0 \quad\text{on }\ker\ell_0\cap\ker\ell_1.       \tag{1}
$$
Otherwise a colored point there and its translate have the same
color, giving the first kind of triangle with $r$.

Let $S$ be the set of nonzero $r$ with $|d(r)|=8$. Write $w$ for
the weight of $Q$. Parseval gives
$$
                            w=48-4|S|.                               \tag{2}
$$
Suppose $r\in S$. The identity $1_D^2=1_D$ gives
$\sum_y d(y)d(y+r)=64d(r)$. The two terms at $0,r$ contribute
$32d(r)$. Every other nonzero term must use two colored points
of different colors, since another single or equal colors would
give a forbidden triangle. Hence $\ell_0(y)=\ell_1(y)=1$ on these
terms. Each has magnitude 16, so at least sixteen such points $y$
are needed. In particular neither linear form vanishes.

If $\ell_0=\ell_1$, condition (1) puts the whole one-set of $Q$
inside $\ell_0=1$. A quadratic vanishing on $\ell_0=0$ factors
as $\ell_0$ times an affine polynomial, by separating off this
coordinate. The weight is 16 or 32, and in the latter case
$Q=\ell_0$. Weight zero is excluded by the sixteen terms.

If the two forms are independent, their simultaneous one-set has
size sixteen, so $Q=1$ throughout it. Set $b=\ell_0+\ell_1$, which
is nonzero. Together with (1) this gives $Q=\ell_0$ on $\ker b$.
On $b=1$ the function $Q$ toggles under translation by $r$, so
$w=32$. Also $Q=\ell_0+bL$ for some affine $L$. Its polar form has
rank two since it has rank at most two and gives $b\ne0$ against $r$.

There are now just three possibilities, each contradictory.

1. **Weight 16.** The one-set is an affine four-space and every
   $r\in S$ has $\ell_0=\ell_1$ constant one on it. There are only
   two possible linear forms with that property. For each prescribed
   $\ell_0$ there is at most one $r$ if $Q_0$ has trivial polar
   radical. Otherwise the possibilities lie in one coset of its
   two-dimensional radical. Two differing by $s_0$ would give a
   triangle of three singles, so at most two remain. This gives
   $|S|\le4$ whereas (2) gives eight.
2. **Linear $Q$ of weight 32.** Here $\ell_0=\ell_1=Q$ for every
   $r\in S$. The same counting gives at most two choices, against
   four in (2).
3. **Nonlinear $Q$ of weight 32.** Both small slices must have full
   affine dimension six. For a small-slice single $s_i$ we would have
   $\ell_i=0$ in (1), forcing $Q$ to vanish on a hyperplane, hence
   to be linear at this weight. Thus the polar form of $Q_0$ is
   nondegenerate. For each $r\in S$ the polar form of $Q$ against $r$
   is nonzero. These $r$ are pairwise orthogonal under that form.
   Otherwise their sum has $Q=1$ and gives the first kind of triangle.
   In the nondegenerate two-dimensional quotient by the radical,
   distinct nonzero vectors cannot be orthogonal. Thus the same $b$
   occurs for every $r$. As $Q=\ell_0$ on $\ker b$, there are at
   most two choices of $\ell_0$ and hence of $r$, again against four.

We conclude $S=\varnothing$ and $w=48$. No small-slice single
can remain either, since (1) with $\ell_i=0$ would force $w\le32$.

## Finding a triangle with the right signs

The signed sum for $Q$ is $-32$, so its polar radical $K$ is a
four-space on which it vanishes. By the weight, the zero set is
exactly $K$. The two small slices now have nondegenerate polar forms.
On each of the three nonzero cosets of $K$ we have $|d|=4$, and
$d$ vanishes on $K\setminus\{0\}$. Thus the 16 points of $D$
restrict bijectively to the characters of $K$, by Fourier inversion
on $K^*$. Write $p(t)\in D$ for the unique point restricting to
$t\in K^*$.

Choose representatives $a,b,c=a+b$ for the three nonzero cosets.
For $j=a,b,c$ put $g_j(x)=d(j+x)/4$ on $K$. These signs are the
normalized Walsh transforms of the functions
$f_j(t)=(-1)^{j(p(t))}$ on $K^*$. Indeed the normalization is
$1/\sqrt{16}=1/4$. Since $f_a f_b=f_c$, orthogonality gives
$$
             \sum_{x,y\in K} g_a(x)g_b(y)g_c(x+y)=64.                 \tag{3}
$$
For example the convolution of $g_a$ with $g_b$ is $4g_c$.
Replacing any two of the three $g_j$ by arbitrary signs gives a sum
of absolute value at most 64. For the unaltered third function,
the matrix $(g_j(x+y))_{x,y\in K}$ has orthogonal rows of length
four, since its transform has constant magnitude four. Apply
Cauchy–Schwarz to the other two vectors of length four. The three
variables $x,y,x+y$ can be permuted by a change of variables.

Use the color signs $h_j(x)=(-1)^{Q_0(j+x)}$ and their sums $m_j$.
Each $|m_j|\le8$, since the restriction to a four-space of a
nondegenerate alternating form on a six-space has radical dimension
at most two. Also $\sum_jm_j=0$, because both $Q_i$ have weight
28 and agree on $K$ but take opposite values elsewhere.
The indicator of equal colors at $a+x,b+y,c+x+y$ is
$$
  \frac14(1+h_a(x)h_b(y)+h_b(y)h_c(x+y)+h_c(x+y)h_a(x)).
$$
Its sum is $(256-\sum_j m_j^2/2)/4\ge40$. Its sum weighted by the
three signs in (3) is at least $(64-3\cdot64)/4=-32$. Thus some
equal-color triangle has positive sign product. This is the second
kind of triangle, giving the required contradiction.
