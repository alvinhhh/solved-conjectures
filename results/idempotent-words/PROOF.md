# A parity test for idempotent Temperley–Lieb words

[Kauffman, §2, p. 4](https://arxiv.org/pdf/2609.34282v2#page=4)
asks for an algebraic characterization of idempotents in the monoid
presentation. [Paper 158, §10](https://rstation.ai/problems/math/papers/158)
specifically asks for a criterion on the generator word.

Write a word on $n$ strands as
$$
 w=\delta^a U_{i_1}\cdots U_{i_m},\qquad
 a\in\mathbb N_0,\qquad 1\le i_j<n .
$$
Here $\delta$ is the free central generator. The other relations are
$U_i^2=\delta U_i$, $U_i U_j U_i=U_i$ for adjacent subscripts, and
commutation for subscripts at distance greater than one. We use $n\ge1$
and allow an empty list. The answer concerns elements of this monoid.
No additive combinations or inverses of $\delta$ are used.

## Answer

Make a binary matrix $A$ with rows and columns indexed by letter
positions, in the order written. Put
$$
 A_{jh}=\mathbf1_{\{h<j,\ |i_j-i_h|=1\}},\qquad
 d=m-\operatorname{rank}_{\mathbb F_2} A .
$$

**Theorem.** The word is idempotent exactly when $a=0$ and the
following number is **odd**:
$$
 \#\{\pi\in S_m:\ |i_j-i_{\pi(j)}|=1\ \text{for every }j,\quad
              \#\{j:\pi(j)>j\}=d\}.
$$

Equivalently,
$$
 a=0,\qquad [t^d]\det(A+tA^{\mathsf T})=1
                   \quad\text{over }\mathbb F_2.                 \tag{1}
$$
In the determinant expansion the sign disappears, and an allowed
entry contributes $t$ exactly for an excedance. The empty determinant
is one. A necessary condition is that even and odd subscripts occur
equally often, since every allowed permutation exchanges the two
sets of positions.

For example, $U_1U_2$ has $d=1$ and its single admissible permutation
is the transposition. For $U_1U_2U_3U_4$ the lower matrix has rank
three, again giving $d=1$. Here the only possible permutation is
$(1\,2)(3\,4)$, with two excedances. The second word fails.

We prove (1) by applying binary linear algebra to planar matchings.
[The power formulas](POWERS.md) recover the ranks and numbers of
circles for **every** power using the pencil, the partition of
positions by equal subscript and the strand count. They also give
the corresponding test when circles are erased.

## The dimension counted by the triangle

Use the planar matching model for the presentation, with a separate
nonnegative count of removed circles. See
[Borisavljević, Došen and Petrić, p. 16](https://arxiv.org/pdf/math/0008187#page=16)
and the description in [Dolinka and East, §1](https://arxiv.org/pdf/1602.01157).
In a generator diagram the two affected slots are joined above and
joined below. Every other slot goes straight through. Multiplication
stacks the diagrams in the written order from top to bottom.

Write $v=U_{i_1}\cdots U_{i_m}$. Let $r_k$ be the number of through
strings of $v^k$, $b_k=(n-r_k)/2$ the number of bottom pairs, and
$c_k$ the total number of circles formed by the $km$ letters. In
particular $r_0=n$ and $b_0=c_0=0$. The scalar of $w^k$ has exponent
$ka+c_k$.

Color each connected component of a stack by a single bit. Set
every upper boundary bit to zero and leave the lower boundary free.
The space of colorings has dimension
$$
                        D_k=c_k+b_k.                            \tag{2}
$$
Indeed each component is an internal circle or a path between two
boundary points. The free components are precisely the circles and
the paths between bottom points. This use of colors is the binary
specialization of the block-coloring construction of
[East, Johnson and Kambites, §§3–4](https://arxiv.org/pdf/2605.04630).

For one copy, now allow any top vector $x\in\mathbb F_2^n$.
Let $R$ have $j$th row $(e_{i_j}+e_{i_j+1})^{\mathsf T}$ for the
standard basis of the slot space. At letter $j$ the old values in its
two slots must coincide. Record as $z_j$ the difference between the
new common bit and the old one. Earlier letter $h$ changed the sum
of these two bits by $z_h$ if the subscripts are adjacent, and by
zero otherwise, including the case of equal subscripts. Thus the
necessary and sufficient equations for a coloring, with bottom
vector $y$, are
$$
               Rx=Az,\qquad y=x+R^{\mathsf T}z.                 \tag{3}
$$
Reading the word reconstructs every intermediate bit from $x,z$,
so this parametrization has neither missing colorings nor
multiplicities. Since $RR^{\mathsf T}=A+A^{\mathsf T}$, equation
(3) gives $Ry=A^{\mathsf T}z$.

## Why equality of two dimensions suffices

In a product no through string can avoid going through both factors.
Moreover, every old bottom pair of the lower factor and every old top
pair of the upper factor survives. Thus $b_2\ge b_1$. If equality
holds then the upper and lower pairs in $v^2$ are exactly those of
$v$. The remaining ends must be matched in order by planarity. Hence
the two matchings coincide. The converse is immediate.

Also $c_2\ge2c_1$ since the circles already inside each copy remain.
If $w^2=w$, then $2a+c_2=a+c_1$ forces $a=c_1=c_2=0$, and
$b_2=b_1$. Conversely, when $D_2=D_1$ both nonnegative differences
$c_2-c_1$ and $b_2-b_1$ vanish, so $c_2=c_1=0$ and the matching
is unchanged. We have proved
$$
                 w^2=w\iff a=0\text{ and }D_2=D_1.              \tag{4}
$$
This is where the free circle scalar matters. For instance $U_1$
alone has an idempotent underlying matching, but squaring it adds a
circle.

## The coefficient test

With top zero, (3) gives $D_1=d$. For two copies the increments
$z,z'$ satisfy
$$
                Az=0,\qquad Az'=A^{\mathsf T}z.
$$
Projection to $z$ has a $d$-dimensional kernel. Its image is the
kernel of the map
$$
   \Phi:\ker A\longrightarrow\mathbb F_2^m/\operatorname{im} A,
          \qquad z\longmapsto A^{\mathsf T}z+\operatorname{im} A .
$$
Both spaces in this map have dimension $d$. Hence $D_2=D_1$ exactly
when $\Phi$ is invertible.

To see what the determinant measures, choose domain and codomain
bases separately so that the matrix of $A$ becomes
$\operatorname{diag}(I_{m-d},0_d)$. Under the **same** left and right
changes of basis let the matrix of $A^{\mathsf T}$ become $B$. Its
bottom right $d$ by $d$ block represents $\Phi$. The basis changes
have determinant one over $\mathbb F_2$. In
$\det(\operatorname{diag}(I_{m-d},0_d)+tB)$ each of the last $d$
rows must contribute a factor $t$. At degree $d$ all other rows
must use the diagonal ones, leaving exactly the determinant of that
bottom right block. This proves (1), by (4).

The computation can therefore use two ordinary eliminations over
$\mathbb F_2$, one to reduce $A$ while tracking the changes to
$A^{\mathsf T}$, the other to test the block. This takes $O(m^3)$
field operations and $O(m^2)$ bits for the matrices. It requires
neither a permutation search nor a computation of normal forms.
