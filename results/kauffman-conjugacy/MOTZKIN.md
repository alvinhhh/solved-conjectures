# How many product reversals connect two Motzkin diagrams?

The Motzkin monoid $M_n$ consists of noncrossing partial matchings of two rows of $n$ points. Stack the left factor above the right, retain the connections on the outer boundary and erase every component confined to the middle. An isolated point on either row is allowed. This is the planar partial Brauer monoid, with no loop weight or extra zero for mismatched strings.

The **cyclic shift graph** has the diagrams as vertices. Join $uv$ and $vu$ for every $u,v\in M_n$. One edge is primary conjugacy, and connectedness is its transitive closure. Every step uses two square factors on the original $n$ points. Rank counts the strings joining opposite rows. Write $s$ for the eventual rank of powers and $N=n-s$.

**Theorem.** There is one component for each $s=0,\dots,n$. Its diameter is

$$
\begin{cases}
0 & s=0,\ n\le 1,\\
n & s=0,\ n\ge 2,\\
N & s=1,\\
N+\max(0,\lfloor N/4\rfloor-1) & s\ge2.
\end{cases}
$$

The excess over $N$ first occurs at $n=10$, $s=2$. Two parallel folded strings give an endpoint at distance nine from a shift on the eight remaining positions.

## Proof and context

For any product, $(uv)^{j+1}=u(vu)^jv$ gives one inequality between eventual ranks. Exchanging $u,v$ gives the reverse. Each rank occurs by fixing that many positions and isolating the rest. The [positive-rank proof](POSITIVE.md) gives compression and padding, the path bound and the two-cut obstruction. The [rank-zero proof](ZERO.md) combines two compressions in parallel and distinguishes opposite shifts by the order of their lifted endpoints. Together these prove both connectivity and sharpness.

The qualitative classification also follows from [Kudryavtseva, Proposition 3, Corollary 6 and Theorem 2](https://arxiv.org/pdf/math/0605698#page=7) and the regularity, rank classes and trivial subgroups in [Dolinka, East and Gray, §2, in particular Proposition 2.6](https://arxiv.org/pdf/1512.02279v2#page=8). The subgroup parts are idempotents, and two idempotents are related precisely when they are in the same $\mathcal D$-class. For cyclic shift distances in other families see [Cain and Malheiro, §§1–2](https://arxiv.org/abs/1709.03974). The result here determines the exact metric within each component.

This is a supplement to [Araújo, Bentz, Kinyon, Konieczny, Malheiro and Mercier, Problem 7.3](https://arxiv.org/pdf/2301.04252v3#page=50), which asks about conjugacies in relatives of the partition monoid. The question does not specifically ask for diameters.

[Alghazzawi and Leroy](https://doi.org/10.1080/00927872.2018.1513011)
study closure by product reversal, and [Abdi and Leroy](https://arxiv.org/abs/2105.02049)
study the corresponding graph metric for rings. In a Motzkin path
each factor must itself be a planar partial matching of the given
degree. For the related use of interface graphs to track paths
and cycles when multiplying diagrams, see
[Dolinka et al., §3.1](https://arxiv.org/abs/1507.04838v3).

## Finite checks

Run `python3 -IB verify_motzkin.py` with Python 3.10 or later. The [checker](verify_motzkin.py) enumerates all diagrams through $n=4$, forms all 107,016 ordered products, constructs the full graph and checks each distance bound with breadth-first search from every vertex. It also checks planarity and stable rank two for the shift and cable examples at $n=4k+2$, $1\le k\le9$. The larger distances follow from the proof. The code checks only the endpoints at those larger sizes.
