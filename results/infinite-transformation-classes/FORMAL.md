# The formal lower-bound encodings

[LowerOrbit.lean](../../lean/LowerOrbit.lean) uses Init and proves separation statements for transformations on a fixed carrier. The statements concern maps themselves. The translations from the given parameters to infinite cardinals below use ordinary ZFC. In the formulas put $\kappa=|X|\ge\aleph_0$, $\theta=\kappa^+$, $\mu=\min(\kappa,2^{\aleph_0})$.

## Functional graphs

The equation in LowerOrbit.Hom is $g(a(x))=b(g(x))$. Otto means that a map of this kind exists in each direction. Connected means that any two forward orbits meet, with different times allowed. This is exactly undirected connectivity since eventual meeting is an equivalence containing every edge. NoPast says that the predecessor relation is well founded, so in particular there is no cycle or double ray.

For a component name $i$, a ray vertex is $(i,n,[])$. Its rank is the specified ray value. A symbol added to the front of a list selects a prospective lower rank. If this rank is smaller than that of the shorter list, the edge deletes the symbol. Otherwise the vertex has the current ray rank and goes to the next ray vertex. This convention uses every list, including lists that fail a descent test. The map is total on the very same set for every code.

At every vertex, every smaller rank occurs at an immediate predecessor. This fact and strict increase along an edge imply that intertwiners cannot lower rank. A drop would give a further drop with a strictly smaller target rank. The theorem compare_rays compares two arbitrary tails after the image reaches a ray. Component choices need not be injective.

## The three instantiations

1. **connected_codes** uses a well-order on $B$ of cardinality $\kappa$. For each function $\mathbb N\to B$ it gives a connected transformation with well-founded predecessor relation. Mutual intertwiners imply equality of the functions. The carrier is the product of a singleton, $\mathbb N$ and the finite lists on $\mathbb N\times B\times\mathbb N$. It has cardinality $\kappa$.
2. **union_codes** uses the same $B$ and a set $I$ of $\mu$ distinct binary sequences, with the inclusion as address map. Replacing the singleton by $I$ leaves the carrier size $\kappa$. The codes are functions $I\to B$. Here too mutual intertwiners imply equality. In both proofs a block of length $b+1$ tests one coordinate. Every coordinate recurs in arbitrarily wide blocks. Testing both a bit and its complement prevents maps between different addresses. The final coordinate of a rank is the absolute ray position and strictly increases inside a block.
3. **initial_codes** uses $B=\theta$ in its initial ordinal order and an alphabet $A$ of cardinality $\kappa$. For each $b\in B$ enumerate every element of $[0,b)$ by a map $A\to B$, with repetitions allowed. For $b=0$ any map works. This is possible since all these initial segments have size at most $\kappa$. The ray at parameter $b$ has ranks $(b,n)$ in lexicographic order. The common list alphabet is $(A\sqcup\{\ast\})\times\mathbb N$. A separate symbol selects the same first coordinate and a smaller second one. The carrier has size $\kappa$ even though the family is indexed by $\theta$.

A single bijection per construction transports its whole family to $X$. Such transport preserves connectedness, well-foundedness and intertwiners. For $\nu=\aleph_0$ or $\mu$, each function $\nu\to\theta$ has bounded range by regularity of $\theta$, so $\theta^\nu=\max(\theta,\kappa^\nu)$. Taking the larger of the applicable lower bounds yields the sharp connected and global lower bounds. These cardinal identities, transport, the upper bounds and finite-lag separation are external to the three Lean statements.
