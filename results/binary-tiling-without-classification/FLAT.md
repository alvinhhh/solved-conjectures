# The flat nonzero spectrum

**Theorem.** Let $B$ be a set of 32 points in a binary vector space
$V$ of dimension eight. Suppose $W_B(a)\in\{0,8,-8\}$ for every
nonzero $a\in V^*$. Then the support of $W_B$ contains a
three-dimensional linear subspace.

We reduce to a matching problem on six labels. The finite calculation
uses [check_flat.py](check_flat.py) and integer arithmetic. No
classification of Hadamard matrices or binary codes is used. We write
$W_B(a)=\sum_{b\in B}(-1)^{a(b)}$.

## The twelve-point sections

Suppose no such space exists. By Parseval the set $S$ of nonzero
supported frequencies has size $(256\cdot32-32^2)/64=112$. Every
affine evaluation on $B$ has weight divisible by four. Hence any
two affine evaluations have even intersection, by taking the weight
of their sum. Every affine hyperplane section has point sum zero,
by pairing its indicator with each linear evaluation.

For $x\in S$ let $C_x$ be its smaller side, of size twelve, and
$D_x$ the other side, of size twenty. Use $x$ as the first coordinate
and a seven-space for the other coordinates. At a nonzero frequency
on this seven-space the two lifts have Walsh sums $d+c,d-c$, up to
sign, where $c,d$ are the coefficients of the two sides. In
particular $|c|\le8$, so $C_x$ spans its hyperplane affinely. If an
affine evaluation cuts out two points of $C_x$, then $|c|=8$, forcing
$d=0$ and making both lifts supported.

Let $E$ be the code of affine evaluations on $C_x$. This is a
length-twelve binary space of dimension eight. The all-ones word
lies in $E$ and in its orthogonal complement $E^\perp$, by even
cardinality and point sum zero. Take a basis of $E^\perp$ starting
with this word. Its twelve columns are $(1,t)$ with $t$ in the binary
three-space. Two positions have the same $t$ precisely when their
two-point indicator belongs to $E$. Three equal columns would give
three two-point indicators summing to zero. Their linear parts on
the hyperplane are distinct and nonzero, since the indicators are
nonconstant and no two are complementary. Both lifts of all three
are supported, yielding a three-space together with $x$.

Thus each label occurs at most twice. The singleton labels sum to
zero since each row of the basis is even. There are either four
doubled labels and four singletons, or six doubled labels. Indeed two
distinct singletons cannot sum to zero. In the first case the four
singletons form an affine plane and the four doubled labels form
its parallel mate. In the second case two labels are missing.

The affine planes in $C_x$ correspond exactly to the weight-four
words of $E^\perp$, as four distinct binary points sum to zero
precisely when they form a plane. Nonconstant words in $E^\perp$
are indicators of affine hyperplanes on the label cube, counted
with multiplicities. In the first case only the four singleton
labels give weight four. In the second, the hyperplane must contain
both missing labels. There are three such planes, partitioning the
six present labels into three pairs. Thus $C_x$ contains one or
three affine planes, respectively. In the second case each plane
is a union of two doubled labels.

## At least one section has six pairs

For $v\ne0$ put $k_v=|B\cap(B+v)|/2$, the number of unordered
pairs of difference $v$. Then
$$
 \sum_v k_v=496,\qquad
 \sum_{x\in S}(-1)^{x(v)}=8k_v-16,\qquad
 \sum_v k_v^2=1216,
$$
where the sums over $v$ omit zero. The first is the pair count.
The second follows by inverting $W_B^2$ at $v$, and the third by
Parseval for the same autocorrelation, giving
$4\sum k_v^2=(32^4+112\cdot8^4)/256-32^2$.

If $P=b+U$ is an affine plane in $B$, the number of $x\in S$
vanishing on $U$ is $16+2\sum_{v\in U\setminus\{0\}} k_v$, by averaging
the second identity over $U$. The signed sum of
$\operatorname{sign}(W_B(x))(-1)^{x(b)}$ over those $x$ is 28.
Indeed inversion of $W_B$ gives $(256-32)/8=28$ at every point of
$P$, and averaging kills the other frequencies. A negative sign
selects the smaller side. Therefore exactly
$\sum_{v\in U\setminus\{0\}}(k_v-2)$ smaller sides contain $P$.

Let $n$ count the sections with six pairs. Each choice of two
different pairs of difference $v$ gives a plane with that direction,
and each such plane arises once for that fixed $v$. Counting
incidences of planes with the smaller sides gives
$$
 112+2n=\sum_v\binom{k_v}{2}(k_v-2).
$$
Consequently $\sum_v k_v(k_v-2)(k_v-3)=4(n-56)$.
All summands are nonnegative for integer $k_v\ge0$, so $n\ge56$.

## Six labels in five coordinates

Choose a section $C=C_x$ with six pairs, and put $D=D_x$.
The six pair indicators lie in $E$, are independent and sum to
the constant one. Their linear parts on the seven-space therefore
span dimension five. Use the first five indicators as affine
coordinates, extending them to $V$ arbitrarily. Write
$L=\{e_1,\ldots,e_5,0\}$ for the resulting labels, each used twice
in $C$. On a fiber the remaining coordinate space $K$ has dimension
two. The two points over each label differ by a nonzero vector of
$K$. The three planes found above pair the six labels so the two
differences in each matched pair agree. The three resulting directions
are different, since any further equality would give a fourth plane.

For each nonzero functional of $K$ exactly one of those three
directions is killed. An additional coordinate using this functional
therefore leaves two labels unsplit and splits the other four.
One may add an affine function on the five coordinates so the two
unsplit labels both give bit zero. This works since the labels are
distinct. Thus the possible pairs of unsplit labels must cover $L$,
in fact by a perfect matching. We test each pair separately, allowing
the bit assignments on $D$ to be unrelated between tests.

## Projecting the twenty points

We use integer masks $0,\ldots,31$ on the five coordinates, bit
$32$ for the original cut $x$, and $\mathbf1=31$. Dot products are
binary. Affine changes preserve the subspace question because
translations only affect signs.

Write $n_z$ for the multiplicity of label $z$ in $D$. On the first
five coordinates the coefficients of $C,D$ are
$$
 c(i)=12-4\operatorname{wt}(i),\qquad
 d(i)=\sum_z n_z(-1)^{i\cdot z}.
$$
For $i\ne0$, the numbers $d(i)\pm c(i)$ must have magnitude zero
or eight. Thus $d$ vanishes at weights one and five, is a signed
four at weights two and four, and is zero or a signed eight at
weight three. Also $d(0)=20$. The function `possible_images` lists
the fifteen signs after fixing the four independent masks
$3,5,9,17$ to $+4$. This is valid because adding multiples of the
indicator of $D$ to the label coordinates allows an arbitrary
translation on $D$ alone. Setting the odd-weight entries provisionally
to zero gives inverse numerators $16(n_z+n_{z+\mathbf1})$, necessarily
nonnegative multiples of 16.

For each triple from the six masks $1,2,4,8,16,31$, both lifts of
each individual mask are supported. Each pair sum has a unique
supported lift, whose cut bit is $[c(i)\ne d(i)]$. If the three cut
bits sum to zero, choose lifts of the three masks realizing those
bits on the pair sums. The three masks are independent. Their sum has
weight three and would complete a supported three-space if its $d$
were nonzero, since both lifts would then work. So set this entry
to zero. For all remaining weight-three entries try all three
choices and invert $d$. Keep just the integral nonnegative vectors
$(n_z)$. This gives 370 normalized vectors.

The six labels are an affine basis. Every permutation extends to
an affine change, and translations on $D$ alone are allowed.
The function `representatives` uses the five adjacent transpositions
and the five unit translations to traverse these orbits. It visits
intermediate vectors even when they are not normalized. There are
eight representatives.

## Adding one coordinate

Fix an unsplit pair $a,b\in L$ and put $v=a+b$. Let $m_z$ count the
ones on $D$ over label $z$. The coefficients at masks with the new
bit turned on are
$$
 c'(i)=2((-1)^{i\cdot a}+(-1)^{i\cdot b}),\qquad
 d'(i)=\sum_z(n_z-2m_z)(-1)^{i\cdot z}.
$$
The new bit has four ones in $C$. Weight divisibility and point
sum zero on its one-section imply
$$
 \sum m_z=0\pmod4,\qquad \sum (m_z\bmod2)z=\mathbf1+v,
$$
since the four split labels sum to $\mathbf1+v$. The functions
`halves` and `refinements` join two lists by these exact constraints,
with $0\le m_z\le n_z$.

An affine flip of the added bit on $D$ is available whenever its
linear part vanishes at $v$. Indeed choose its constant on $C$
to make it zero at $a,b$, and choose the constant on $D$ independently
using the cut. Such a flip preserves the split fibers. At a singleton
label on $D$, if some remaining flip toggles the bit there, set that
bit to zero and restrict future flips to the ones fixing it. This
greedy choice meets every orbit by induction, and is the only
further normalization.

The test `viable` requires $|d'(i)|=4$ if $c'(i)\ne0$, and
$|d'(i)|\in\{0,8\}$ otherwise. It then checks each supported
plane in the first six frequency coordinates. A translate of the
plane lying wholly in the supported new coset would supply a
three-space. The code rejects that refinement. It records an edge
if even one refinement survives.

Run `python3 -IB check_flat.py`. Of the eight projections, six have no
edge, one has a single edge, and one has a four-cycle. Every graph
has an isolated vertex. Thus none can realize the three unsplit
pairs required by $K$, proving the theorem.
