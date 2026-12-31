# Which unions of right rays give different classes?

The notation here is $\kappa=|X|\ge\aleph_0$, $\theta=\kappa^+$, $\mathfrak c=2^{\aleph_0}$ and $\mu=\min(\kappa,\mathfrak c)$. We use the version and page numbers of [Araújo, Konieczny and Malheiro, *Conjugation in Semigroups*, arXiv:1301.1568v3](https://arxiv.org/pdf/1301.1568v3), published in [Journal of Algebra 403 (2014), 93–134](https://doi.org/10.1016/j.jalgebra.2013.12.025).

## The count and the step in question

[Problem 8.2, p. 39](https://arxiv.org/pdf/1301.1568v3#page=39) asks to narrow the interval from $\theta$ to $\theta^{\aleph_0}$ for the number of $\sim_c$ classes in $T(X)$ with a connected representative. The [proof for total maps](PROOF.md) gives exactly the **upper endpoint**, already among maps without cycles or double rays.

For all classes of these maps the exact answer in ZFC is
$$
                          \theta^\mu .
$$
This concerns the powerset count in [Theorem 5.16(2), p. 30](https://arxiv.org/pdf/1301.1568v3#page=30) for partial maps and its use in [Theorem 6.4(3), p. 34](https://arxiv.org/pdf/1301.1568v3#page=34) for total maps. The component criteria in Theorems 5.3 and 6.1 are consistent with the answer above.

The difficulty is the inference **after** [(5.1), p. 32](https://arxiv.org/pdf/1301.1568v3#page=32). The chosen components have pairwise inequivalent height sequences. For two different index sets, the proof picks a component present on just one side. It concludes that the two unions cannot be conjugate because that component has no equivalent on the other side. But the criterion only asks for a dominating component in each direction. The choices need not be inverse matchings.

For example, take $A$ to be a bare right ray, and $B$ a ray with an additional incoming path of length $2i$ at its $i$th vertex for each $i\ge1$. All internal vertices and starting vertices of these paths are fresh. Along the chosen rays their height sequences are $i$ and $2i$, respectively, as in [Example 6.2](https://arxiv.org/pdf/1301.1568v3#page=33). There is a homomorphism $A\to B$, whereas no fixed shift of $i$ dominates $2i$. Yet
$$
                           A\sqcup B\quad\text{and}\quad B
$$
map to each other. Use inclusion in one direction, and the identity on $B$ together with the ray homomorphism on $A$ in the other. Each component can have size $\kappa$ by adding leaves at vertex 1 without changing its heights. Relabel the two structures onto the same $X$ for total transformations. For the partial-map construction one can use fixed disjoint copies and restrict to the indicated supports. In either setting the two unions are $\sim_c$-equivalent. The example shows precisely why (5.1) is insufficient.

## The role of earlier work

The directed comparison of heights on connected monounary algebras also appears in [Jakubíková–Studenovská, *Homomorphism Order of Connected Monounary Algebras*](https://doi.org/10.1007/s11083-020-09539-y), [author text, Definition 4.1 and Corollary 4.8](https://www.researchgate.net/publication/345402648_Homomorphism_Order_of_Connected_Monounary_Algebras). In this terminology a monounary algebra is a set with one selfmap.

A family of components with **no** homomorphism between distinct members does permit a powerset construction. [Gavalec and Jakubíková, *Mathematica Slovaca* 28 (1978), 263–276, Theorems 1–3](https://www.dml.cz/handle/10338.dmlcz/136182) give the sharp continuum bound for such a connected family, attain it with countable members, and use disjoint unions for the disconnected case. See also Theorem 6.7 and Remark 6.8 of the later author text for an antichain of increasing integer sequences and the width bound.

Consequently for $\kappa\le\mathfrak c$ the powerset count can be recovered from earlier work. Use $\kappa$ incomparable sequences, realize their components on disjoint supports, and vary the nonempty subsets. Padded copies preserve the comparisons. For $\kappa>\mathfrak c$ no such connected antichain of size $\kappa$ exists. A width bound alone does not give a count of all classes. The [downset argument](PROOF.md) instead bounds the number of possible complements by small pointwise coinitial families and realizes many separately labelled chains.

## Cardinal arithmetic

For $\kappa\le\mathfrak c$ one has $\mu=\kappa$ and $2^\kappa\le\theta^\kappa\le(2^\kappa)^\kappa=2^\kappa$. Also whenever $2^\kappa=\kappa^+$ we have $\theta\le\theta^\mu\le 2^\kappa=\theta$. In particular the expressions agree everywhere under GCH.

Strict inequality is relatively consistent. Over GCH prescribe
$$
2^{\aleph_0}=\aleph_1,\qquad
2^{\aleph_1}=\aleph_2,\qquad
2^{\aleph_2}=\aleph_4 .
$$
This uses only the set-sized case of [Easton's theorem, Jech, *Set Theory*, §15, Theorem 15.18 and the proof starting on p. 232](https://fa.ewi.tudelft.nl/~hart/37/onderwijs/set_theory/Jech/15-applications_of_forcing.pdf#page=8). The three arguments are regular, the prescribed values are increasing, and each has cofinality above its argument. For $\kappa=\aleph_2$ in that extension,
$$
\theta^\mu=(\aleph_3)^{\aleph_1}
 =\max\{\aleph_3,(\aleph_2)^{\aleph_1}\}
 =\aleph_3<\aleph_4=2^\kappa .
$$
The middle equality uses bounded ranges in $\aleph_3$, then $\aleph_2=2^{\aleph_1}$. Thus the proof gap is unconditional, while numerical disagreement depends on cardinal arithmetic.

## Partial maps

The same formulas hold for $\sim_c$ in the monoid $P(X)$ of all partial maps, both overall and for the family in Theorem 5.16(2) with at least one component of right-ray-only type and no cycle. The lower bounds use the total maps from [the construction](PROOF.md). We justify the upper bounds, spelling out the role of the zero because Otto conjugacy by itself is universal here.

For a nonzero partial map $a$, a partial map $g$ is allowed as a witness precisely when its domain contains the image of $a$. Indeed otherwise precompose $a$ by a one-point map hitting a preimage of an omitted value. Conversely any nonempty left multiple has a value in that image. With $ag=gb$, comparison of domains then forces $g$ to be defined on the whole support $\operatorname{dom}(a)\cup\operatorname{im}(a)$, to preserve every edge, and to send sinks to sinks. A sink is an image point at which the map is undefined. Conversely such a map on the support, undefined elsewhere, is an allowed intertwiner. This is the graph description of [Theorem 3.8](https://arxiv.org/pdf/1301.1568v3) used in [Theorem 5.3](https://arxiv.org/pdf/1301.1568v3#page=23). In particular on total maps partial witnesses must themselves be total. The empty map contributes one class.

Each component either has an infinite forward walk from every point, or every vertex eventually reaches the same sink. No homomorphism of the specified kind can send a component of one kind into the other. The first kind uses exactly the total-map argument, with at most $\kappa$ points altogether. The empty collection of that kind gives at most one further choice.

For a sink component, record the ordinal height of its sink when the incoming tree is well founded. Otherwise give it a single extra top value $\infty$. A homomorphism taking the sink to the sink exists exactly from a smaller or equal value to a larger or equal one. Necessity follows by induction on heights or preservation of an infinite backward walk. For sufficiency in the well-founded case extend from the sink by increasing distance, choosing for every child a predecessor with sufficient height. For an infinite backward walk ending at the target sink, send vertices of distance $j$ to the point $j$ steps back on that walk.

Thus the sink data up to mutual maps form just an initial segment of $\theta$ with a possible extra top element. There are at most $\theta$ possibilities including the empty segment. Multiplication by this bound leaves $\theta^\mu$ unchanged. For a connected support, the sink case alone contributes at most $\theta$ and the other case at most $\theta^{\aleph_0}$. The lower bounds already have a connected total representative when required.
