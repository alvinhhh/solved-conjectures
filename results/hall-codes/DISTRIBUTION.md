# How many codes produce each series?

[The order-72 example](CHAINS.md) · [Classification](OPTIMUM.md)

Use the hypotheses and notation of [the classification](OPTIMUM.md).
For a set of steps $A$ and a code $B$ write $B-A=G$ with unique
representations. Call the code normalized if $0\in B$. In the symmetric
case this is the usual tiling $A\oplus B=G$.

To specify the choices in [Construction 5.1 of Wang et al.](https://arxiv.org/pdf/2403.02205v1#page=22),
start by dividing out the full period group of $A$. Then alternately
divide out the full period group of the current image of $B$ and that
of the current image of $A$, projecting both sets each time. Use the
same $B$ throughout. This gives a uniquely determined series for each
code. We count its fibers.

## Why the procedure works

If one set in a tiling has a subgroup of periods, the other projects
injectively modulo that subgroup. A collision would give a repeated
representation upstairs. The images still tile, by counting, and
dividing out the full group of periods makes the periodic set aperiodic.

Consider any nontrivial even stage after this last operation on $A$.
Use the local notation $P=\mathbb Z/p^a$, $Q$, $A$, $B$ in that quotient.
The image of $A$ generates, contains zero and is aperiodic, so its size
is greater than one. Let $\alpha$ be its highest active digit. By the
[digit formulas](COUNT.md) every code has the following group of periods
among its translations:

$$
          p^{\alpha+1}P\times L,\qquad
 L=\langle y-y':(x,y),(x',y')\in A,\ x\equiv x'\pmod{p^\alpha}\rangle.
$$

Indeed higher digits are free, and all lower digit functions are
unchanged by a shift in $L$. The $P$ component of the period group is
exactly $p^{\alpha+1}P$. A larger one would contain $p^\alpha$ and
would change a prescribed digit with its inputs fixed. The displayed
group is nontrivial, since otherwise $\alpha=a-1$ and $L=0$, making
$A$ periodic in its top digit.

After taking the full quotient by the periods of $B$, the top surviving
digit of the image of $A$ is active and its children have equal labels
in the new complementary quotient, since the kernel contains $L$.
That image is periodic by the order-$p$ subgroup in this digit.
The next operation therefore strictly decreases the size of the image
of $A$. A generating image containing zero can become a singleton only
in the trivial quotient. This proves termination and gives precisely
the required injection and full periodic steps.

## Counting all lifts versus prescribing the exact periods

Fix a series $H_0,\ldots,H_{2t}$ with full periods for $A$. Put
$G_i=G/H_i$ and write $A_i,B_i$ for the images there. With $h_j,\kappa_j$
as in [the exponent formula](OPTIMUM.md), put

$$
 c_0=|H_0|=p^{\ell-h_0},\qquad
 c_j=|H_{2j}/H_{2j-1}|=p^{h_{j-1}-h_j}\quad(1\le j\le t).
$$

For a single quotient by the period group of a closed neighborhood,
the section count is already in [Cameron, Yap and Zhou, Lemma 4.9](https://arxiv.org/pdf/2507.11871v2#page=15).
We repeat the lifting operation and impose exact periods at the
intermediate stages.

Start with the singleton complement in $G_{2t}$. Given a normalized
complement $B_{2j}$, lift it to a section $B_{2j-1}$ containing zero.
It complements $A_{2j-1}$ because the latter is a full inverse image.
Then take the full inverse image of this section in $G_{2j-2}$, which
complements $A_{2j-2}$ by injectivity of the step projection. Finally
take a section through zero across $H_0$. All choices are recoverable
by projection, so there is no overcounting.

Without restricting the period groups of the sections we get
$c_j^{\kappa_j-1}$ choices at step $j$, since $|B_{2j}|=\kappa_j$,
and $c_0^{m-1}$ at the end. Their product is $p^{E_H}$ in the notation
of (4) of [the classification](OPTIMUM.md). This proves that lower
bound directly. The resulting codes can have larger periods than the
ones used to construct them.

To produce exactly this series by the stated procedure, each section
$B_{2j-1}$ must be **aperiodic**. Its full inverse image then has
precisely the required period group $H_{2j-1}/H_{2j-2}$ and conversely.
No such restriction applies to the section across $H_0$, since that
initial step uses periods of $A$.

For $j<t$, let $W_j$ be the prime-to-$p$ part of
$H_{2j+1}/H_{2j}$ in $G_{2j}$. Set $W_t=0$. Write $\mu(0,X)$ for
the Möbius function of the subgroup lattice, characterized by
$\sum_{X\le U}\mu(0,X)=\mathbf{1}_{U=0}$.
The number of normalized codes producing exactly the specified series is

$$
 \boxed{\displaystyle
 c_0^{\,m-1}
 \prod_{j=1}^t\left(
    \sum_{X\le W_j}\mu(0,X)c_j^{\,\kappa_j/|X|-1}
 \right).}
$$

To prove this, suppose the later choices have already been made with
the correct full stabilizers. Then $\operatorname{Per}(B_{2j})$ has
prime-to-$p$ part $W_j$. A section cannot have a nontrivial $p$-period:
such a period would generate a group containing the unique subgroup
of order $p$, which lies in the nonzero kernel of the section map.
This would put two lifts above one point. Any remaining period of the
section lies in the complementary component, which projects isomorphically
through this step, and must project to a period of $B_{2j}$.

Identify $W_j$ with its unique lift in that component. For $X\le W_j$
the $X$-invariant sections have one choice of lift on each $X$-orbit
of $B_{2j}$, extended to the orbit by translation. Every orbit has size
$|X|$ and the orbit of zero is fixed by normalization. This gives
$c_j^{\kappa_j/|X|-1}$ sections. Summing with the indicated coefficients
counts exactly the sections whose period subgroup is trivial, independently
of the shape of $B_{2j}$. Multiplication in reverse order proves the
formula.

Every factor is positive. In a section through zero, choose a nonzero
$P$ coordinate for every other point lifting a zero $P$ coordinate.
This is possible since $c_j\ge p$. A prime-to-$p$ period would move
zero to another point with zero $P$ coordinate, and a $p$-period has
already been excluded. Thus **every** full series is realized. Summing
the formula over all such series gives $N_0$. Translation preserves
period groups at every step, so multiplying each count by $p^\ell$
gives the corresponding number of all codes.

## The example on 72 vertices

For the cyclic group on [72 vertices](CHAINS.md), the two long series
have $c_1=c_2=3$ and $\kappa_2=1$. In the first, $\kappa_1=4$ and
$W_1$ is cyclic of order four. There are $3^3-3=24$ normalized codes.
In the second, $\kappa_1=2$ and $W_1$ has order two, giving $3-1=2$.
The short series contributes one.

| Subgroup indices | Unrestricted normalized lifts | Codes giving these full periods |
|---|---:|---:|
| $72,36,12,3,1$ | 27 | 24 |
| $72,18,6,3,1$ | 3 | 2 |
| $72,9,1$ | 1 | 1 |

Only the last column partitions the codes. The middle column explains
how the bound for a fixed series can be sharp even when some of its
codes produce other series.

Here the first period already determines the whole series. The same
numbers therefore follow from [Hu et al., Corollary 5.3](https://arxiv.org/pdf/2611.22849v1#page=7).
Their $\nu=(1,2)$ and $\Delta=(1,4)$ give 9, 27 and 243 codes with
period dividing 9, 18 and 36 respectively. Taking differences and
dividing by nine to count codes through zero gives $1,2,24$.

## The example on 2430 vertices

In [the second example](CHAINS.md#the-example-on-2430-vertices) the
first period no longer suffices. Here the active positions are $0,2,3$
and the complementary factor has order 10. The subgroups $L_1,L_2,L_3$
in [the classification](OPTIMUM.md) have orders $10,2,1$, from the
differences $1,45,270$. Thus $K=(1,15,30,90)$ including the endpoint.
These give $3^{43}$ normalized codes by the digit count, equivalently
by Hu et al. with $\nu=(1,3,4)$ and $\Delta=(1,5,10)$.

Conditions (1) and (3) of the classification give all possibilities
for $(|D_2|,|D_3|)$. If $|D_2|=10$, a proper $D_3$ must exclude the
subgroup of order two, so its order is 1 or 5. Equality is also
possible. If $|D_2|=2$, either 1 or 2 is possible for $|D_3|$.
The formula above now counts each class of codes through zero.
The order-one final $W_t$ is omitted from the fourth column.

| Subgroup indices | $(\lvert D_2\rvert,\lvert D_3\rvert)$ | Unrestricted lifts | Orders of earlier $W_j$ | Codes returning this series |
|---|---|---:|---|---:|
| $2430,810,270,135,45,3,1$ | $(2,1)$ | $3^{43}$ | $2,5$ | $(3^{29}-3^{14})(3^{14}-3^2)$ |
| $2430,810,270,27,9,3,1$ | $(10,1)$ | $3^{31}$ | $10,1$ | $(3^{29}-3^{14}-3^5+3^2)3^2$ |
| $2430,162,54,27,9,3,1$ | $(10,5)$ | $3^7$ | $2,1$ | $(3^5-3^2)3^2$ |
| $2430,405,45,3,1$ | $(2,2)$ | $3^{28}$ | $5$ | $3^{28}-3^4$ |
| $2430,81,9,3,1$ | $(10,10)$ | $3^4$ | $1$ | $3^4$ |

For instance the order-ten subgroup gives inclusion and exclusion
over the subgroups of orders two and five, with intersection of the
two invariance conditions giving invariance under all ten elements.
The last column sums to $3^{43}$. Its first two entries separate
the two different continuations after period 810.

For this cyclic example, **all five counts** also follow from
[Hu, Wang, Wang and Zhu, Theorem 6.1 and Corollary 6.2](https://arxiv.org/pdf/2611.22849v1#page=8).
Let $M$ be the fundamental period of the centers. Their $L$ is the
modulus left after removing the full stabilizer of the tile projected
modulo $M$. The fundamental period of the centers modulo $L$ is their
partition period $P_0e$. These are the first two odd indices and here
they determine the whole series. In table order the pairs $(M,P_0e)$
are $(810,135)$, $(810,27)$, $(162,27)$, $(405,3)$ and $(81,3)$.
Equations (6.1), (6.3), (6.4) and (6.6) give $E(e)\Lambda(e)$ for
the unrestricted number of codes with that pair of periods. Each
code has 90 centers and translation preserves the series, so the
fraction through zero is $90/2430=1/27$. This gives the last column.

## Equal indices can describe different subgroups

Take $P=\mathbb Z/125$, $Q=(\mathbb Z/2)^2$ with basis $e_1,e_2$.
For $-12\le x\le12$ take $(x,f(x))$ where $f$ has values $0,e_1,e_2$
on the classes $0,\pm1,\pm2$ modulo 5, respectively. This symmetric
set generates both factors and hence the product by coprimality.
Its active positions are 0 and 1. We have $K=(1,4,20)$ including the
endpoint. Each of the five subgroups $D_2$ gives a distinct series.

Taking $D_2=Q$ accounts for one normalized code. Each of the three
lines in $Q$ accounts for $5-1=4$. With $D_2=0$, the subgroup
lattice of $Q$ has Möbius values $1$ at zero, $-1$ on the lines
and $2$ at $Q$. The contribution is $5^3-3\cdot5+2=112$, so the
sum is $125$, in agreement with $5^{1+4-2}$. The three choices of
line give identical sequences of indices and distinct subgroups.

[distribution.py](distribution.py) enumerates partitions by translates
and recovers the groups of periods directly as sets of elements in the
original group. It compares both counts for each series in this example
and four others.
