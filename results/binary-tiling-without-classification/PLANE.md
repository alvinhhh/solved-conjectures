# A four-point section forces a three-space

**Theorem.** Let $B$ have 32 points in an eight-dimensional binary
space. Suppose every nonconstant Walsh coefficient is divisible by
eight. If some coefficient has magnitude 24, the Walsh support
contains a three-dimensional linear subspace.

## Splitting off the plane

Each affine evaluation has weight divisible by four, so the
intersection of any two such evaluations has even size, by taking
the weight of their sum. Thus every affine hyperplane section has
point sum zero. The smaller side of a cut $x$ of magnitude 24 is a
four-point affine plane. Translate it to a linear plane $L$ and use
coordinates $(x,u,v)$ with $u\in U=\mathbf F_2^5$, $v\in L$.
The small side is $(0,0,L)$. Write the other 28 points as
$(1,u,v)$ for $v\in D_u$.

Suppose the support contains no three-space. Put
$$
 n(u)=|D_u|,\qquad
 g_i(u)=\sum_{v\in D_u}(-1)^{i(v)}
 \quad(0\ne i\in L^*),\qquad d=\widehat n.
$$
Hats denote unnormalized Walsh transforms on the 32-element space.
At $(e,y,0)$, $e\in\mathbf F_2$, the coefficient of $B$ is
$4+(-1)^e d(y)$. Thus every $d(y)$ is four modulo eight. Write
$$
 T=\{y\ne0: |d(y)|>4\},\qquad
 Y_i=\{y:\widehat g_i(y)\ne0\}.
$$
For the two lifts $(e,y,i)$ with $i\ne0$ the coefficients are
$(-1)^e\widehat g_i(y)$, so both are supported if $y\in Y_i$.
Both lifts are also supported on $T$. Hence
$$
 T\cap(Y_i+Y_i)=\varnothing,\qquad
 0\notin Y_i+Y_j+Y_k
$$
for the three distinct nonzero indices $i,j,k$. Otherwise three
nonzero frequencies summing to zero in $U^*\oplus L^*$ have both
lifts supported. Adjoining the cut $x$ gives a three-space.

In particular $\widehat{g_i^2}$ vanishes on $T$ by convolution.
Also $\sum_u g_i(u)g_j(u)g_k(u)=0$ by the second exclusion and
Fourier inversion. The summand is $+1$ on a singleton fiber and
$-1$ on a three-point fiber, and zero otherwise. Thus there are
equally many of each, say $r$. Denote the counts of size two and
size four by $l,z$ respectively. Then
$$
             l=14-2r-2z,\qquad \sum n^2=56+2r+8z.
$$
On the other hand, $d(0)=28$ and $d(y)^2=16\bmod128$ throughout.
Thus $\sum n^2=40+4\lambda$, for
$\lambda=\sum_{y\in T}(d(y)^2-16)/128$. In particular $r$ is even
and $T$ is nonempty.

## Restricting the fiber sizes

Set $H=\sum_i g_i^2=n(4-n)$ by Parseval on $L$. We have
$$
 h=\sum H=4l+6r,\qquad h_2=\sum H^2=16l+18r,\qquad
 \sum nH=2h .
$$
The last equality uses the equal counts of singletons and triples.
In Fourier coordinates the constant term in $32\sum nH$ is $28h$.
Outside zero and $T$ the coefficients $d(y)$ have magnitude four,
and on $T$ the transform of $H$ vanishes. By Cauchy–Schwarz,
$$
               81h^2\le(31-|T|)(32h_2-h^2).                    \tag{1}
$$
Indeed the other terms must sum to $36h$.

This forces $z\ge3$. For clarity, substituting $l=14-2r-2z$ gives
the following values of $31(32h_2-h^2)-81h^2$ at $z=0,1,2$.
A dash indicates negative $l$.

| $r$ | 0 | 1 | 2 |
|---|---:|---:|---:|
| 0 | $-129024$ | $-67584$ | $-20480$ |
| 2 | $-108416$ | $-54144$ | $-14208$ |
| 4 | $-91392$ | $-44288$ | $-11520$ |
| 6 | $-77952$ | $-38016$ | — |

A two-point fiber contributes a signed two to just one $g_i$. Let
$l_i$ count those fibers. Thus $g_i$ has support size $2r+l_i$ and
squared norm $2r+4l_i$. All its transformed values are divisible
by eight. Hence
$$
           |Y_i|\le r+2l_i,\qquad
           (2r+l_i)|Y_i|\ge32\quad\text{if }g_i\ne0.            \tag{2}
$$
The first follows by Parseval and the second by bounding each
squared coefficient by $(2r+l_i)\sum g_i^2$.

If $r=2$, (2) gives $l_i\ge2$ for all three indices, whereas
$l\le4$. If $r=4$ we have $l=0$ and $z=3$. If $r=0$, every
positive $l_i$ is at least four by (2).

## The remaining patterns

If $r=4$, each $g_i$ is supported on eight points with values
$\pm1$. If $r=0$ and some $l_i=4$, that $g_i$ is supported on
four points with values $\pm2$. In either case the absolute sum of
the entries is eight. Thus any nonzero transformed value attains
this bound. Writing $P$ for the affine span of these entries'
positions, $Y_i$ is a coset of the annihilator of its direction
space. Indeed one sign-aligning character exists and the other
aligning characters differ by a constant on $P$. By Parseval
$|Y_i|$ is four or eight respectively. The support fills $P$, of
size eight or four respectively.

Project $n$ modulo the direction space of $P$. All nonzero
coefficients of the projection have magnitude four because its
dual is $Y_i+Y_i$, which misses $T$. With $m=|Y_i|$ the projected
multiplicities have sum of squares $(28^2+(m-1)16)/m$. For $m=4$
this is 208, impossible since the fiber $P$ alone has mass
$4+4\cdot3=16$. For $m=8$ the sum of squares is 112, impossible
since $P$ has mass eight and $8^2+20^2/7>112$.

It remains to treat $r=0$ with $l=6,8$ or zero. When $l=6$ or
eight, all $l$ two-point fibers now contribute to a single $g_i$.
Their positions form a set $R$ with $g_i^2=4\,1_R$. Thus $\widehat{1_R}(y)=0$ on $T$.
Consequently $|d(y)|\le4z$ on $T$, since only full fibers contribute.

For $l=6$, $g_i/2$ equals $\pm1$ on $R$, zero elsewhere, and its
transform is divisible by four. Subtracting the transform at any
frequency from its value at zero shows every linear evaluation
has even weight on $R$. Thus $\widehat{1_R}(y)$ is two modulo
four everywhere, contradicting nonempty $T$.

For $l=8$ we have $z=3$, hence $|d|=12$ throughout $T$. Thus
$|T|=\lambda=10$. Now (1) gives $81\cdot32^2\le21(32\cdot128-32^2)$,
which is false.

## Full fibers

Finally let $l=r=0$. The whole set is a union of eight cosets of
$L$. It suffices to find a supported three-space for the resulting
eight-point set in six dimensions, since each such coefficient
is multiplied by four upstairs.

Let the eight points have affine dimension $d$. Work on their
affine span after translation. We need a supported $(d-3)$-space
there, lifting by the annihilator of dimension $6-d$. This is
immediate in dimension three and follows by Parseval in dimension
four. In dimension five take a nonzero supported frequency $y$ for
the Walsh transform $W$ of the eight points. Since the indicator
squares to itself,
$\sum_t W(t)W(t+y)=32 W(y)$. Terms at zero and $y$ give only
$16 W(y)$, so a further term supplies a supported plane.

In dimension six the affine evaluation code has dimension seven
in length eight. Its dual is generated by a word of weight four,
six or eight, by the constant evaluation and distinctness of points.
For weight four, take three unit words outside the dual support.
For weight six, take the plane of even words on three positions
of the dual support and one unit word outside. Weight eight for the dual word is impossible,
since the original cut isolates a single point among the eight
cosets. In each construction the three-dimensional word space
consists of words of weight at most three, so the passage to
linear parts is injective and all its Walsh sums are nonzero.
This proves the theorem.
