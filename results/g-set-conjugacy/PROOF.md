# Natural conjugacy for arbitrary group actions

Let $G$ act on a set $X$ on the left. Use the composition convention of [Araújo et al., §4.4, pp. 313–317](https://run.unl.pt/server/api/core/bitstreams/bf832e57-a364-476a-883e-344af72902c1/content#page=38), so that $(uv)(x)=u(v(x))$. We treat [Problem 7.4, p. 347](https://run.unl.pt/server/api/core/bitstreams/bf832e57-a364-476a-883e-344af72902c1/content#page=72), which asks for the nonabelian extension. The first criterion needs neither finiteness nor commutativity. The second gives an orbit trim for finite actions.

Write $S=\operatorname{End}_G(X)$. For $a,b\in S$, natural conjugacy asks for $u,v\in S$ with
$$
                    ua=bu,\qquad vb=av,\qquad vbu=a,\qquad uav=b.       \tag{1}
$$
Thus $vu$ fixes the image of $a$ pointwise and $uv$ fixes the image of $b$ pointwise. This ambient witness interpretation is already available in [Shah and Parray, Theorem 3.5 and Corollary 3.6](https://as.yazd.ac.ir/article_2724_047788c8b2df53db06fa3b98e077b8ec.pdf#page=6). We eliminate the ambient extensions by identifying precisely what must be preserved at each image point.

## The decorated image

Put $Y_a=a(X)$. For $y\in Y_a$, let
$$
            \mathcal F_a(y)=\{H\le G:\exists x\in X,\ a(x)=y,\ H\le G_x\},
              \qquad G_x=\{k\in G:kx=x\}.
$$
This is the family of subgroups having a fixed point in the fibre. In particular all its members are subgroups of $G_y$. It is downward closed, and
$$
                     \mathcal F_a(ky)=k\mathcal F_a(y)k^{-1}.           \tag{2}
$$
Indeed $x\mapsto kx$ bijects the two fibres and conjugates their point stabilizers. One can equally allow arbitrary subsets of $G$ in the definition. If every element of the subset fixes $x$, so does the subgroup it generates, and conversely.

**Theorem.** Two elements $a,b$ of $S$ are naturally conjugate if and only if there is a $G$-equivariant bijection $f:Y_a\to Y_b$ such that
$$
           f(a(y))=b(f(y)),\qquad
           \mathcal F_a(y)=\mathcal F_b(f(y))\qquad(y\in Y_a).          \tag{3}
$$
The equality is of actual families of subgroups in $G$, with $f$ ranging over the possible equivariant identifications. Replacing them by lists of $G$-conjugacy classes can lose information.

For necessity restrict $u,v$ from (1) to the two images. They give inverse equivariant morphisms of the image systems. For $a(x)=y$ we have $b(u(x))=f(y)$ and $G_x\le G_{u(x)}$. This gives inclusion of the first family in the second. The reverse inclusion follows from $v$.

For sufficiency we prove the precise extension criterion. Suppose $f:Y_a\to Y_b$ is equivariant and intertwines the restrictions, without assuming bijectivity. Then it extends to $u\in S$ satisfying $ua=bu$ exactly when
$$
                         \mathcal F_a(y)\subseteq\mathcal F_b(f(y))
                                      \qquad(y\in Y_a).              \tag{4}
$$
The preceding necessity argument works for one map. Conversely keep $f$ on $Y_a$. For one representative $x$ of every orbit outside $Y_a$ choose
$$
                z\in b^{-1}(f(a(x)))\qquad\text{with}\qquad G_x\le G_z .
$$
This is possible by (4) applied to $G_x\in\mathcal F_a(a(x))$. Set $u(kx)=kz$. This is well-defined because $kx=lx$ implies $l^{-1}k\in G_x\le G_z$. It is equivariant, and $b(u(kx))=k f(a(x))=u(a(kx))$. The same equation holds on $Y_a$ by the hypothesis on $f$. Distinct outside orbits impose independent choices. This proof uses choice for general sets.

Apply (4) to $f$ and $f^{-1}$ in (3). The two extensions are inverse on the images, hence satisfy (1). This also covers empty $X$, with the unique empty maps.

For finite actions one gets the number of ordered pairs in (1). Let $T_a$ contain one representative per orbit outside $Y_a$, and write $Z^H$ for the points of $Z$ fixed by $H$. For $f$ as in (3) put
$$
                 L_{a,b}(f)=\prod_{x\in T_a}
                      |(b^{-1}(f(a(x))))^{G_x}|.
$$
Then the number is $\sum_f L_{a,b}(f)L_{b,a}(f^{-1})$. Indeed $f$ is recovered from each witness pair, and the independent orbit choices above are exactly the choices of its extensions. Equation (2) or direct transport shows independence of the representatives.

## A trim for finite groups and finite sets

Let $K(a)$ be the functional digraph of $a$ on the $G$-orbits. An orbit is initial if it has no incoming edge, and internal otherwise. The internal orbits are exactly those contained in $Y_a$, since every map of transitive $G$-sets is onto its target orbit.

Fix an internal orbit $Q$, choose $y\in Q$, and put $H=G_y$. For each incoming orbit $P$ with $a(P)=Q$ take $x\in P$ with $a(x)=y$. Record the **$H$-conjugacy class** of $G_x\le H$. The choice of $x$ does not matter, since $H$ acts transitively on $P\cap a^{-1}(y)$. Choosing a different $y$ transports all this data simultaneously by conjugation.

Order these classes by inclusion up to conjugation in $H$. This is a partial order for finite groups, since mutual inclusion up to conjugation forces equal orders. The following rule is applied using the original graph.

1. Retain every internal orbit.
2. At $Q$ consider the maximal classes among **all** incoming orbits. For each maximal class already represented by an internal predecessor, add nothing. For every other maximal class retain a single initial predecessor of that class. Discard the remaining initial predecessors.

Keep the union of retained orbits with its $G$-action and the restriction of $a$. This is the trimmed system. Its image is precisely $Y_a$. Indeed an internal orbit with an internal predecessor keeps it, and one with only initial predecessors keeps at least one maximal class. Moreover the family at every image point is unchanged. At $y$ it is the union of the downward closures of the $H$-conjugacy classes just considered, and removing the indicated redundancies preserves that union.

**Finite trim theorem.** The two maps are naturally conjugate if and only if their trimmed systems are equivariantly isomorphic with the indicated maps. All allowed choices in trimming have isomorphic outcomes.

An isomorphism of trims restricts to (3), by the image and family observations. Conversely suppose (3) holds. At $y$ and $f(y)$ the stabilizer $H$ is literally the same by equivariant bijectivity. The maximal incoming classes agree, since their conjugacy classes in $H$ are the orbits of the inclusion-maximal subgroups in the two equal families. Also $f$ matches all internal predecessors and their classes. Thus it pairs the retained initial predecessors, one for each still unrepresented maximal class. For matched orbits $P,P'$ choose $x\in P$ over $y$ and $x'\in P'$ over $f(y)$ with equal stabilizer. This is possible by moving the latter point under $H$. Sending $kx$ to $kx'$ gives an equivariant bijection that respects the edges. Each initial orbit feeds exactly one target orbit, so these bijections and $f$ fit together. Taking $a=b$ and $f$ the identity also proves independence of the choices.

## Orbit coordinates and the abelian specialization

An orbit-level test for trim isomorphism avoids expanding the retained points. Choose a representative $x_i$ of each retained orbit, let $H_i=G_{x_i}$, let $p(i)$ be its successor orbit and choose $s_i$ with $a(x_i)=s_i x_{p(i)}$. Then $H_i\le s_i H_{p(i)}s_i^{-1}$. Use primes for the other system. A trim isomorphism is exactly a graph isomorphism $\pi$ and a simultaneous choice of cosets $d_iH'_{\pi(i)}$ such that
$$
 H_i=d_i H'_{\pi(i)}d_i^{-1},\qquad
 s_i d_{p(i)}H'_{\pi(p(i))}=d_i s'_{\pi(i)} H'_{\pi(p(i))}.             \tag{5}
$$
The first equality makes $kx_i\mapsto k d_i x'_{\pi(i)}$ a well-defined equivariant bijection between the two orbits. The second is exactly the edge equation at $x_i$. Thus (5) is necessary and sufficient. Incoming classes at $p(i)$ are computed from the subgroups $s_i^{-1}H_i s_i$ there.

For abelian $G$ the incoming classes become literal subgroups. The two retention rules discard exactly the initial orbits removed in §4.4 of the paper. The first equality of (5) requires preservation of stabilizers. Along a cycle all these stabilizers coincide by the inclusions around the cycle, say they are $H$. Multiplying the second equalities around the cycle gives equality of the products of the $s_i$ and $s'_{\pi(i)}$ modulo $H$. These products are precisely the paper's cycle labels. Conversely, choose one $d_i$ per cycle, propagate by the second equality along that cycle, and use equality of the labels for consistency on return. Then choose the remaining $d_i$ backwards along the trees, for example $d_i=s_i d_{p(i)}(s'_{\pi(i)})^{-1}$. This recovers the necessity, sufficiency and equivalence in Theorems 4.27–4.29.

## Why the target stabilizer matters

Let $G=\langle r,s\mid r^4=s^2=1,\ srs=r^{-1}\rangle$ have order eight. Put $H=\langle r^2,s\rangle$, $K=\langle s\rangle$ and take the disjoint union
$$
                         X=\{*\}\sqcup G/H\sqcup G/K\sqcup G/K
$$
with the left coset actions and one fixed point. Both maps fix $*$ and send $G/H$ to $*$. On the two copies of $G/K$ let $a$ use $uK\mapsto uH$ on both, and $b$ use this map on the first copy and $uK\mapsto urH$ on the second. They are well-defined since $K\le H$ and $H$ is normal.

The ordinary orbit graphs agree, as do the $G$-conjugacy classes of the orbit stabilizers and the sole cycle label. Yet at $H$ the maximal predecessor stabilizers for $a$ consist of $K$ alone, while for $b$ they are $K$ and $r^{-1}Kr=\langle r^2s\rangle$. These subgroups are conjugate in $G$ but distinct in the abelian group $H$. By (2) the number of maximal subgroups is constant across each target orbit. No equivariant bijection of the images can match these families, so natural conjugacy fails.
