# The root restriction and the zero exception

Write $S=C(e)$ for the centralizer in $T(X)$ of an idempotent transformation on a nonempty set $X$. Put $R=Xe$ and $X_r=e^{-1}(r)$, $k_r=|X_r\setminus\{r\}|$. Maps act on the right. Commutation with $e$ means exactly that roots map to roots and $X_r$ maps into $X_{ra}$. This description and the rank-one partial-map model below are classical, see [Araújo and Konieczny (2003)](https://doi.org/10.1016/S0021-8693%2803%2900499-X).

## At least two roots

The monoid has no zero. Right multiplying any element by a constant map to $r\in R$ gives that constant, and two such constants are different. Thus $\sim_c$ is Otto conjugacy, the existence of intertwiners each way. The test reduces exactly to $T(R)$:
$$
             a\sim_c b\text{ in }S
          \quad\Longleftrightarrow\quad
             a|_R\sim_c b|_R\text{ in }T(R).
$$
Indeed $ag=gb$ restricts to the roots. Conversely if $f:R\to R$ intertwines the root actions, then $g=ef$ belongs to $S$ and $ag=gb$. Apply this in both directions. Every root action occurs, by the same construction.

An explicit invariant is the mutual-homomorphism type of the functional graph on the roots, given by [Araújo, Konieczny and Malheiro, Theorem 6.1](https://arxiv.org/pdf/1301.1568v3#page=33). For clarity its three cases are as follows.

1. If there are cycles, record the set of cycle lengths minimal under divisibility. A cycle maps to a cycle of dividing length. Once there is a target cycle, any acyclic component also maps into it by following a forward orbit and choosing cycle predecessors for incoming vertices.
2. Without cycles, all graphs with a double ray have one common type. All acyclic components map to a double ray by the same construction, and an image of a double ray can only repeat if there is a cycle.
3. Otherwise take one forward orbit per component and record its sequence of incoming ordinal heights, with height the supremum of the predecessor heights plus one for each predecessor and empty supremum zero. Record the **downward closure** of these sequences under $s\preceq t$ if $s_i\le t_{i+m}$ for all $i$ and one fixed $m\ge0$. This is independent of the orbits chosen. See [the component proof](https://github.com/alvinhhh/solved-conjectures/blob/main/results/infinite-transformation-classes/PROOF.md).

If $R$ has finite size $n$, the count is $\sum_{m=1}^n a_m$ where $a_m$ counts partitions of $m$ into distinct parts with none dividing another, including the one-part partition. Every such collection of cycle lengths fits as soon as its sum is at most $n$, since extra roots can feed a cycle. This is independent of the sizes of the fibres, even when $X$ is infinite. The size of the centralizer class for a root class $\mathcal C$ is
$$
                    \sum_{\alpha\in\mathcal C}
                           \prod_{r\in R}(1+k_{r\alpha})^{k_r}.
$$
For fixed $\alpha$ every nonroot over $r$ independently chooses any point over $r\alpha$.

If $|R|=\lambda$ is infinite, the count is
$$
                     F(\lambda)=(\lambda^+)^{\min(\lambda,2^{\aleph_0})}.
$$
Here we use the [downset enumeration](https://github.com/alvinhhh/solved-conjectures/blob/main/results/infinite-transformation-classes/PROOF.md), including the [correction to the powerset argument](https://github.com/alvinhhh/solved-conjectures/blob/main/results/infinite-transformation-classes/CORRECTION.md). The ability to map several components into one matters in case 3.

## Exactly one root

If $R=\{r\}$, its constant map is a zero. Deleting $r$ identifies $S$ with the partial transformation monoid $P(Y)$ for $Y=X\setminus\{r\}$. Undefined values are represented by $r$ and $r$ stays fixed. The zero is a singleton class. For nonzero partial maps the exact test is an edge-preserving map between their supports in each direction, required also to send sinks to sinks. The support is the union of domain and image. Indeed an allowed partial intertwiner $g$ for $a$ must be defined at every image point, as follows by testing nonzero left multiples using one-point maps. This condition also suffices for the nonvanishing test. Then $ag=gb$ forces $g$ to be defined on the domain as well, to preserve arrows, and to send sinks to sinks. A map on the support with these properties, undefined elsewhere, gives the required equality. See [Theorems 3.8 and 5.3](https://arxiv.org/pdf/1301.1568v3#page=23).

For an explicit version separate the components with infinite forward walks from those ending at sinks. The former use the three cases above, allowing the family to be empty. The latter use the downward closure of the sink heights with an extra top value for an infinite backward path, as in [the partial-map argument](https://github.com/alvinhhh/solved-conjectures/blob/main/results/infinite-transformation-classes/CORRECTION.md). Sink-preserving maps cannot mix these two groups of components.

For $n=|Y|$ finite the count is
$$
                      \sum_{m=0}^n \max(1,n-m)\,a_m,\qquad a_0=1.
$$
This includes $n=0$. After using $m$ vertices for the minimal cycles one can take no sink component in the support (height zero), or realize any positive $h$ with $h+1\le n-m$. Conversely these heights require the indicated number of vertices. See [the finite formulas](https://github.com/alvinhhh/solved-conjectures/blob/main/results/primitive-partitions/CLASSES.md). For infinite $|Y|=\lambda$ the count is $F(\lambda)$ by the partial-map argument above.
