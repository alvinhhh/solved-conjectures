# A dimension criterion for infinite affine spaces

[Question and references](README.md) · [Formal statement](../../lean/AffineClassification.lean)

**Theorem.** Let $E$ be an infinite affine space over a field $K$ with $|K|>2$. There exist disjoint subsets $U,V$ of size at least two such that

$$
E=U\ \dot\cup\ V\ \dot\cup\
\bigsqcup_{(a,b)\in U\times V}\bigl(L(a,b)\setminus\{a,b\}\bigr)
$$

if and only if $\dim_K E\ge 3$. Here $L(a,b)$ is the affine line through $a,b$. Necessity also holds when $E$ is finite.

## Mixed lines

Choose an origin and write $L(a,b)=\{sa+(1-s)b:s\in K\}$. Call a pair of nonempty disjoint sets $U,V$ a [packing](../../lean/AffineDefs.lean) if every mixed line $L(a,b)$, with $a\in U$ and $b\in V$, contains no other endpoint from $U\cup V$, and distinct mixed pairs give lines meeting only at a shared endpoint.

Equivalently, if $a,c\in U$, $b,d\in V$ and

$$
sa+(1-s)b=tc+(1-t)d,
$$

then $s=t$, with $a=c$ if $s\ne 0$ and $b=d$ if $s\ne 1$. Indeed the line parameter is unique for each fixed pair. At an endpoint only its own coordinate in the pair is determined. Away from the endpoints both coordinates are determined.

A [factorization](../../lean/AffinePartition.lean) is exactly a packing whose mixed lines cover $E$. In a partition the endpoint classes already account for all their members, and any other point specifies a unique mixed pair. Conversely, coverage gives each point a piece, and the packing condition makes that piece unique. For $|K|>2$ every punctured line has a point.

## Why dimension two is too small

Take distinct $a,c\in U$ and distinct $b,d\in V$. Choose a third point $x$ of $L(a,c)$. By coverage, some $L(e,f)$ with $e\in U$ and $f\in V$ contains $x$. If $e=a$ or $e=c$, this line equals $L(a,c)$ and contains two points of $U$, contradicting packing. Thus $e$ differs from both.

The lines $L(c,d)$ and $L(e,d)$ are each disjoint from $L(a,b)$. In dimension at most two, two disjoint lines must have the same direction. Both lines through $d$ would therefore coincide, putting $c,e$ on one mixed line. This [contradiction](../../lean/AffineLow.lean) proves necessity.

## Avoiding spans of triples

Now assume $\kappa=|E|$ is infinite and $\dim_K E\ge 3$. For three points write $[a,b,c]$ for their affine span, allowing repetitions. For any $A\subset E$ of size less than $\kappa$, there exists a point outside all $[a,b,c]$ with $a,b,c\in A$.

If $|K|<\kappa$, even the linear combinations of triples number at most $|A|^3|K|^3<\kappa$. Otherwise $|K|=\kappa$, since a line has $|K|$ points. Take independent vectors $v_1,v_2,v_3$ and consider

$$
C(t)=tv_1+t^2v_2+t^3v_3,\qquad t\in K.
$$

Four distinct parameters give four affinely independent points. In the three chosen coordinates the rows $(1,t,t^2,t^3)$ have nonzero Vandermonde determinant, a product of differences of distinct parameters. Thus any affine span of three points excludes at most three parameters. There are fewer than $\kappa$ triples, so at least one parameter remains. The [formal proof](../../lean/AffineAvoidance.lean) recovers the three directions by successive divided differences. Neither argument needs a characteristic restriction or regularity of $\kappa$.

## Adding a pair to cover a given point

First suppose $(U,V)$ is a packing and $z$ avoids every $[a,b,d]$ for $a\in U$ and $b,d\in V$. Then we may add $z$ to $U$. Repetition of points ensures $z$ is fresh. If $L(z,b)$ meets $L(a,d)$ at $y\ne b$, then $z\in L(y,b)\subseteq[a,b,d]$. An intersection at $b$ requires $b=d$ by the old packing. Two new lines $L(z,b),L(z,d)$ for $b\ne d$ cannot meet away from $z$, since then $z\in L(b,d)$. These checks give the packing condition, and the same rule holds with the classes exchanged.

Suppose now that $A=U\cup V$ has size less than $\kappa$ and that $x$ lies on no mixed line. Pick $r\in K\setminus\{0,1\}$. The affine bijection

$$
T(y)=ry+(1-r)x
$$

fixes $x$. Choose $z$ avoiding all spans of triples from

$$
B=A\cup\{x\}\cup T^{-1}(A).
$$

This is possible because $|B|<\kappa$. Put $w=T(z)$. Then $z,w,x$ are distinct and collinear. First add $z$ to $U$ by the preceding rule.

To add $w$ to $V$, we must avoid $[b,p,q]$ for $b\in V$ and $p,q\in U\cup\{z\}$. If $p,q$ are old, applying $T^{-1}$ to such a span gives a forbidden span for $z$. The other spans are contained in some $[b,z,a]$ with $a\in U$, including when $p=q=z$ because $U$ is nonempty.

If $w\in[b,z,a]$, then $x\in[b,z,a]$ since $x\in L(z,w)$. In an affine expression for $x$ using $b,z,a$, the coefficient of $z$ must be nonzero since $x\notin L(a,b)$. Solving for $z$ gives $z\in[b,x,a]$, contrary to the choice of $z$. This proves the [extension step](../../lean/AffineExtension.lean). The new line $L(z,w)$ covers $x$.

## Completion

Begin with one point in each class, choosing distinct points. Avoidance supplies a point off their line. Extend once to cover that point, obtaining a packing with two points per class.

Using choice, well-order $E$ in order type the initial ordinal of cardinality $\kappa$. Visit each point in that order. Keep the packing if the point is covered and otherwise apply the extension step. Take unions at limit stages. Before stage $\alpha<\kappa$ there are at most $4+2|\alpha|<\kappa$ endpoints, also for singular $\kappa$. A failure of packing would involve at most four endpoints, all already present at a single stage. Thus every limit union and the final union remain packings. Each point stays covered once visited. The [completed pair](../../lean/AffineRecursion.lean) gives the desired partition.

## Two countable examples

In each example use the coordinate vectors $e_1,e_2,\ldots$ available in the space. Start with $U=\{0\}$ and $V=\{e_1\}$. Apply the extension with $x=e_2$, $r=2$ and $z=e_3$. This is valid since $B$ lies in the span of $e_1,e_2$. The resulting seed is

$$
U=\{0,e_3\},\qquad V=\{e_1,2e_3-e_2\}.
$$

Keep $r=2$, visit the listed points in order and skip covered points. For every uncovered point $x$, choose $z$ as specified below and add $z$ to $U$ and $2z-x$ to $V$. The unions over all finite stages define the two classes.

**Rational three-space.** List $\mathbb Q^3$ by increasing maximum of the absolute numerators and positive denominators of its three reduced coordinates, breaking ties lexicographically. At each extension take the least positive integer $t$ for which $z=(t,t^2,t^3)$ avoids all spans of triples from $B$. At each finite stage only finitely many $t$ are excluded by the cubic argument.

**Countable direct sum over $\mathbb F_3$.** Take the finitely supported sequences indexed from $1$. List them by the nonnegative integer with ternary digits given by their coordinates, with coordinate $1$ least significant. Let $j$ be the first coordinate absent from the supports of $x$ and all current endpoints. Take $z=e_j$. Every element of $B$ has zero $j$-th coordinate, so its triples cannot span $z$.
