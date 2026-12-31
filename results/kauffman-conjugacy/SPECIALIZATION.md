# Erasing circles and specializing the scalar

We give two consequences of [the square-witness theorem](PRIMARY.md)
and the [exact diameters](CLASSES.md). One concerns graphs of monoid
elements. The other concerns additive traces of the associated algebra.

## The Jones graph at each stable rank

Let $n\ge1$ and $s$ have the parity of $n$, $0\le s\le n$. Write
$2d=n-s$. For **every** $t\ge n-s$ the quotient erasing loops is
a graph isomorphism from the primary component of $K_n$ with
label $(s,t)$ to the one-step primary graph on Jones diagrams of
stable rank $s$. Here graphs remember adjacency, ignoring the
multiplicities of the factorizations.

Indeed a matching $D$ of stable rank $s$ has $t_D\le d$
contractible circles on closure. Each meets the seam at least twice
and each essential circle at least once. Its unique representative
at drift $t$ is $c^{t-t_D}D$. Products project, so it remains to lift
each Jones edge. Write the two circle-free factors as $f,g$ and put
$fg=c^iD$, $gf=c^jF$ in $K_n$. We have
$$
              i+t_D=j+t_F\le n-s .
$$
For the bound, close the two sectors. Every component meets at least
one seam because neither sector has internal circles. An essential
circle crosses both seams. A contractible one crosses each seam
an even number of times, making at least two crossings in total.
There are $2n$ crossings altogether. Multiplying $f$ by
$c^{t-i-t_D}$ now realizes the edge between the two prescribed lifts.

### Exact threshold for graph isomorphism

The **least** uniform graph threshold is
$$
                  \begin{cases}
                   2d & s>0,\\
                   2d-1 & s=0 .
                  \end{cases}
$$
For $s>0$ and $d>0$, take two rank-$s$ projections. The first
has $d$ adjacent disjoint hooks at the left on each face and
straight strings elsewhere. The other has all its hooks on the
right. These are adjacent after erasure, by reversing the two
rank-$s$ cross products of their halves. In any two-sector
drawing of a lift, every contractible circle visible at the first
cut is to the left of every essential circle. Those visible at
the second cut are all to the right. No circle can belong to
both lists, so $t\ge2d$. When $d=0$ the threshold is zero.

For $s=0$ each Jones vertex already has a lift when $t\ge d$.
Suppose a reversal of circle-free factors costs $2d$ in total.
Each circle then meets exactly two seams counted with multiplicity,
both hits on the same seam by parity. Hence at each cut the
matching is a projection with the same perfect pairing above
and below. Indeed each visible circle is cut into two returning
arcs, one on each face, with the same two endpoints. To lift the
edge more cheaply use [the complementary cuts](PRIMARY.md).
On the first projection retain every upper pair and all but
one outermost lower pair. Reverse top and bottom on the second,
opening any outermost pair there. The residual rectangles have
sizes $0\to2$ and $2\to0$, unique at these sizes. Each return
overlay has $d-1$ circles, so these two records match already at
$t=2d-1$. Every other reversal costs at most this much to begin
with.

For the lower bound take the two rank-zero projections whose
pairings consist respectively of $d$ fully nested hooks and $d$
disjoint adjacent hooks. They are adjacent in the Jones monoid,
again by the cross products of the halves. In any lifted edge,
the $d$ circles visible at the first cut are nested, and the
$d$ at the second are mutually unnested. Two circles visible at
both cuts would have to retain their nesting relation in the
same annulus, which is impossible. At most one is shared, giving
$t\ge2d-1$. For $d=1$ this is simply the minimum drift at which
a lift exists.

The stable-rank description of Jones components also follows from
[Kudryavtseva, Proposition 3, Theorem 1 and Corollary 6](https://arxiv.org/pdf/math/0605698)
or [Kudryavtseva and Mazorchuk, Theorem 2](https://arxiv.org/pdf/0709.4341).
Here the monoid is regular, since a diagram and its reflection
satisfy $DD^*D=D$ after erasure, and the groups are trivial.
Rank determines the $\mathcal D$-class by cutting through the rank
and using the reflected halves as returns. The graph argument
above gives, in addition, the **exact diameter** in $J_n$:
$$
 \begin{cases}
 0 & d=0\text{ or }(s,n)=(0,2),\\
 2d-1 & s>0,\ d>0,\\
 d & s=0,\ n=2d\ge4.
 \end{cases}
$$
In the two nontrivial cases take $t\ge 2d$ in the Kauffman
formula. Degree zero is a singleton. The usual planar-partition
isomorphism with $J_{2n}$ transports the component graphs,
as well as the natural forms.

## The integral cocenter and its base changes

The general link between connected components under product
reversal and the additive commutator quotient is due to
[Mesyan and Vaš, Definition 8, Lemma 10 and Theorem 11](https://arxiv.org/pdf/1502.03766v1#page=4).
See also [Mesyan, Proposition 43](https://arxiv.org/pdf/2503.02148v1#page=31).
Here we compute the image and the effect of specializing the
circle parameter using the component description above.

Let $R=\mathbb Z[\delta]$ with $\delta$ indeterminate. Take
$A_n$ to be the Temperley–Lieb diagram algebra on $n$ strings
over $R$, evaluating removed circles at $\delta$. The cocenter
is the module
$$
       H_n=A_n/\operatorname{span}_R\{ab-ba:a,b\in A_n\}.
$$
The span here is additive. Passing to the two-sided commutator
ideal would define a different quotient.

For $n>0$, annular closure induces an injection into $R[z]$ by
$c^mD\mapsto \delta^{m+t_D}z^{s(D)}$. Its image is
$$
 \left(\bigoplus_{\substack{1\le s\le n\\s\equiv n\bmod 2}}
                               Rz^s\right)
 \ \oplus\
 \begin{cases}
 \delta R& n\text{ even},\\
 0& n\text{ odd}.
 \end{cases}                                                    \tag{1}
$$
Indeed as a $\mathbb Z$-algebra $A_n=\mathbb Z[K_n]$, with
multiplication by the central circle giving the action of $\delta$.
The additive span of the differences of basis products $fg-gf$
is already closed under $\delta$, because a scalar can be placed
in either factor. Taking the quotient therefore gives the free
abelian group on primary components. To see this directly, sum the
coefficients in each component. In the kernel each basis element
can be replaced by any representative of its component by summing
differences along a path, leaving zero. The component labels give
distinct monomials, and their allowed range gives (1).

Now let $S$ be any commutative ring with identity, and evaluate
the circle at $a\in S$. The specialized cocenter is isomorphic to
$S^{\lfloor n/2\rfloor+1}$ as an $S$-module. In fact the commutator
span is the image of the linear map $A_n\otimes_R A_n\to A_n$
sending $x\otimes y$ to $xy-yx$. Tensoring its cokernel with
$S$ gives the new cocenter by right exactness. Formula (1) is
free over $R$ with the displayed positive-degree generators and,
in positive even degree, the extra basis element $\delta$.

In odd degree the specialized annular map is still injective.
In positive even degree its kernel is exactly
$\operatorname{Ann}_S(a)$ times that extra basis vector. In
particular a zero circle parameter loses a whole coordinate in
the ordinary annular evaluation. The coefficient functionals in these free coordinates
identify $S$-linear scalar traces with tuples of elements of $S$
for every specialization. For an ordinary matching $D$,
all coordinates other than $s(D)$ vanish. That coordinate has value
$a^{t_D}$ if $s(D)>0$, and $a^{t_D-1}$ if $s(D)=0$. The second
case is evaluation of a polynomial with the forced circle
already removed, requiring no inverse of $a$. At $n=0$ the
algebra and the cocenter are the ground ring and closure is
injective.

Circle count and nesting number are classical
[Temperley–Lieb trace data, Elias §2.2](https://arxiv.org/html/1003.3416v2).
The deduction here keeps the free circle until after the
fixed-degree computation. A generic trace calculation with an
invertible parameter need not by itself detect torsion before
specialization.
