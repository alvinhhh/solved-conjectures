# The planar mediated-set dichotomy

**Abstract.** For at most three even lattice points in the plane, the maximal mediated set attains one of its two elementary bounds. The proof uses a least-area triangle around a point that fails to be a midpoint. In the exceptional case the even points lie on three rays, and midpoint representations on each ray can use only that ray.

## Statement

Let $\Delta$ be a nonempty set of at most three points of $(2\mathbb Z)^2$. Put $K=\operatorname{conv}(\Delta)$ and $F=K\cap\mathbb Z^2$. For a set $L$ of lattice points put
$$
\operatorname{Mid}(L)=\{(u+v)/2 : u,v\in L\cap(2\mathbb Z)^2,\ u\ne v\}.
$$
A finite lattice set $L$ is $\Delta$-mediated if $\Delta\subseteq L\subseteq\Delta\cup\operatorname{Mid}(L)$. Write $\Delta^*$ for the union of all these sets.

**Theorem.** Either $\Delta^*=\Delta\cup\operatorname{Mid}(\Delta)$ or $\Delta^*=F$, possibly both.

For the vertices of an even lattice simplex in the plane this is [Hartzer, Röhrig, de Wolff and Yürük, Conjecture 2.12](https://arxiv.org/pdf/1910.00502#page=6), the M/H dichotomy attributed to [Reznick (1989)](https://geodesic.mathdoc.fr/item/MAN_1989__283_1_164518/). The conjecture's authors report an earlier announcement by Reznick and explain that the intended article was unfinished. [Powers and Reznick, §5](https://arxiv.org/pdf/1909.11008#page=7) require a further dilation factor of at least two in the planar distinct-summands result. [Blanco and Martínez-Antón, §5](https://link.springer.com/content/pdf/10.1007/s10957-026-03048-5.pdf#page=25) discuss the dichotomy as a conjecture in 2026.

## Proof

Every mediated set lies in $F$. Indeed, if a member lies outside $K$, a linear functional separates it strictly from the compact convex set $K$. Among its maximizers on $L$ take one of largest squared norm. This point is outside $\Delta$, so it is the midpoint of two distinct members of $L$. Both must maximize the functional, whereas strict convexity of squared norm forces one to have larger squared norm, a contradiction. Thus the union defining $\Delta^*$ is finite. It inherits the midpoint witnesses of its members, so it is the greatest mediated set. It contains the mediated set $\Delta\cup\operatorname{Mid}(\Delta)$.

If $F$ is mediated the proof is finished. Otherwise choose $z\in F\setminus\Delta$ with $z\notin\operatorname{Mid}(F)$. In particular $z$ belongs to no mediated set. Translate by $-z$ and put
$$
P=K-z,\qquad C=(2\mathbb Z)^2-z.
$$
The coset $C$ is closed under negation and under sums of three of its elements. The origin is in $P$. There is no nonzero $x$ with $x,-x\in P\cap C$, since translating back would give the missing representation. In fact two nonzero members of $P\cap C$ cannot lie on opposite rays. Reflecting the shorter through the origin would produce a point on the segment from the origin to the longer.

**A minimal triangle.** Consider triples of nonzero points of $P\cap C$ whose convex hull contains the origin. At least one exists by taking the translated original points, repeating points if needed. Every such triple forms a nondegenerate triangle with the origin strictly inside, since otherwise two of its nonzero members would lie on opposite rays. Choose such a triangle $u,v,w$ of least doubled area, possible because doubled areas are positive integers.

Let $a,b,c$ be the barycentric coordinates of the origin in this triangle. Each is strictly below $1/2$. For example, if $a\ge 1/2$, then $-u=(b/a)v+(c/a)w$ belongs to $P$ because the coefficients are nonnegative with sum at most one. This is impossible. Consequently $x=u+v+w\in C$ is strictly interior to the triangle, with barycentric coordinates $1-2a,1-2b,1-2c$. Relabel so that $a$ is smallest. Then
$$
a x+(b-a)v+(c-a)w=0.
$$
The coefficients are nonnegative with positive sum. If $x\ne0$, the triangle $x,v,w$ would be admissible with strictly smaller area. It follows that $u+v+w=0$. In particular $0\in C$, so $C=(2\mathbb Z)^2$.

**Three rays.** We show that every nonzero $q\in P\cap C$ lies on one of the rays through $u,v,w$. Otherwise, since these directions surround the origin, relabel to write $q=\alpha u+\beta v$ with $\alpha\ge\beta>0$. If $\beta\ge1$, then
$$
-w=u+v=\alpha^{-1}q+(1-\beta/\alpha)v\in P.
$$
The two coefficients are nonnegative with sum at most one, so this contradicts the absence of opposite points. If $\beta<1$, let $m=\lfloor\alpha\rfloor$. Then
$$
q'=q-mu=(1-m/\alpha)q+(m\beta/\alpha)v\in P\cap C.
$$
Here the two coefficients again have sum at most one, and subtraction preserves the lattice $C$. Relative to $u,v$, the coordinates of $q'$ are $\alpha-m,\beta$ in $[0,1)$, with at least one positive. Interchanging the two directions if necessary gives $q'=su+tv$ with $1>s\ge t\ge0$ and $s>0$. We have
$$
q'+(s-t)v+s w=0.
$$
Hence the triangle $q',v,w$ contains the origin. Its doubled area is $(1+2s-t)|\det(u,v)|$, strictly less than $3|\det(u,v)|$, the doubled area of the chosen triangle. This contradiction proves the assertion.

**Mediation on the rays.** The original translated points lie on distinct rays because their triangle contains the origin strictly. For any mediated set $L$, all its translated even members are nonzero and lie on the three rays. A midpoint on one of these rays can arise only from two members of that same ray. Indeed, positive multiples of any two of $u,v,w$ sum to a point strictly in their open cone, while the remaining ray lies in the opposite cone. On each ray the nearest and farthest translated even members must therefore both be translated original points, since neither can be the midpoint of distinct points on the ray. There is only one such original point on each ray. Thus the even members of $L$ are exactly $\Delta$. All remaining members are in $\operatorname{Mid}(\Delta)$, proving the other equality. $\square$

## Conventions that affect the statement

* The source's simplicial sets are vertex sets, as made explicit in its proof on manuscript pp. 9–10 using $k+1$ affinely independent points. A condition on the hull alone would allow extra generators and change the result. For example take $\Delta=\{(0,0),(8,2),(2,4),(4,2)\}$. Its even hull points are precisely those four and $(2,2),(6,2)$, by inspecting horizontal slices. There is no pair of distinct even hull points averaging to $(2,2)$. But $(6,2)$ is the midpoint of $(4,2),(8,2)$, and $(4,3)$ is then the midpoint of $(6,2),(2,4)$. The latter point does not lie in $\Delta\cup\operatorname{Mid}(\Delta)$. Both inclusions are strict with this extra generator. Indeed, adjoining all midpoints of distinct even members preserves mediation, so two rounds starting at $\Delta$ suffice to include $(4,3)$. Any mediated set containing $(2,2)$ would have to supply a midpoint pair for it in the hull. The [formal proof](../../lean/MedExtra.lean) rules this out using $x\le 4y$, $y\le 2x$ and $x+3y\le14$ for each endpoint.
* Finiteness or containment in $F$ is essential, as in the source's Theorem 2.4 and algorithm. The proof above shows these two formulations agree. Without either restriction the entire lattice is mediated for any $\Delta$, since each nonzero lattice point $x$ is the midpoint of $0$ and $2x$, and zero is the midpoint of $(-2,0)$ and $(2,0)$. This unrestricted reading contradicts the stated upper bound.
