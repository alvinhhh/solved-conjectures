# Which subgroup series count all the complements of a tile?

[Earlier answer](README.md) · [Formal scope](FORMAL.md)

Let $A$ be a nonempty subset of a finite abelian group $G$. A normalized
complement is a set $B$ through zero such that $A+B$ represents each
element of $G$ exactly once. In an undirected Cayley graph with closed
neighborhood $A$ at zero, these are the perfect codes through zero.
Write $N$ for their number. We translate $A$ to contain zero before
forming its generated subgroup. This translation preserves every
normalized complement and every period group.

A [series](GREEDY.md) alternates projections injective on the tile
with quotients by periods of the tile. Each series retains a family
of complements whose size is a product of powers of subgroup indices.
The product and the family it counts raise several questions.

* **When is it $N$?** The [criterion](GREEDY.md) starts by dividing
  out all tile periods. Then it alternately divides out all common
  periods of the complements and all periods of the tile. Reaching
  the trivial quotient with strict steps is necessary and sufficient.
  If such a series exists, it is unique. In that case every other
  series bound divides $N$ and is at most $N/2$, or $N/3$ in a cyclic group.
  Both constants are attained.
* **Which bounds can maximize the count?** Once $A$ is translated
  to contain zero, suppose it generates $G$. The [comparison](COMPARISON.md)
  reduces the search to full period steps and locally minimal injection
  kernels. The [maximality theorem](MAXIMAL.md) identifies the resulting
  series with inclusion-maximal families, each once. Distinct maximal
  families can overlap and have different sizes. On 225 vertices the
  maximal families in the interval example have sizes 81 and 25, with
  one code in common, accounting for all 105 codes together.
* **What changes inside a proper subgroup?** For $D=\langle A\rangle<G$,
  the [optimum](SUBGROUP.md) depends on the embedding of $D$ in $G$.
  Each optimizer has a prime-index last injection. The [classification](LIFTS.md)
  recovers all maximal families using a constrained search inside $D$.
  Every optimizer uses the same prime index. For lifts of a fixed
  local series at a fixed prime, a [random matrix rank](MULTIPLICITY.md)
  gives the complete distribution of the number of families counting
  a code.
* **Can one series count several specified codes?** For a proper
  tile and a nonempty collection of normalized complements, the
  [joint test](JOINT.md) requires that their union span a proper
  subgroup and that the alternating period reductions reach $G$.
  When $0\in A$ and $A$ generates $G$, the span condition follows
  from the second test. On success that span is exactly the
  least possible last injection kernel. Incompatibility has a witness
  with at most $\sum_{p\mid |G|}\dim_{\mathbf F_p}G/pG$ members.
  This is sharp on cyclic groups. For generating tiles in binary
  dimension $n\ge5$, the [sharp bound](BINARY.md) is
  $\lfloor(n-1)/2\rfloor$.
* **How many lists does some series count?** A
  [Möbius recurrence](TUPLES.md) counts ordered compatible lists
  with repetitions using only subgroup orders, inclusions and tile
  projection sizes. Its highest exponential term gives the largest
  family size and the number of maximizing series. This avoids
  enumerating either codes or series.

## Relation to earlier results

Wang, Serra, Xu and Zhou introduced the alternating subgroup framework
for pyramidal sets in [Definition 1.1](https://arxiv.org/pdf/2403.02205v1#page=4).
Their [§5](https://arxiv.org/pdf/2403.02205v1#page=22) treats longest
chains and code constructions, including the uniqueness assertion
in Lemma 5.2. See the [counterexample](CHAINS.md).
The length comparison
here assumes that a series counts *every* complement and compares it
with series using full period groups. We allow partial periods in the
counting and optimization questions, including the zero initial
subgroup. Our alternating pairs have two strict steps. There can
also be no pairs at all when $A=G$.

The normalized section count appears for circulants in
[Wang et al., p. 8](https://arxiv.org/pdf/2403.02205v1#page=8).
[Cameron, Yap and Zhou, Lemma 4.9](https://arxiv.org/pdf/2507.11871v2#page=15)
give the period-quotient lifting count in connected abelian Cayley
graphs. Fixing the point over zero leaves one fewer free choice.
The common-period condition on a tile is uniform periodicity in
[Fan and Zhang, p. 3](https://arxiv.org/pdf/2408.12901v1#page=3).
[Hu, Wang, Wang and Zhu, Corollary 5.3](https://arxiv.org/pdf/2611.22849v1#page=7)
already give exact counts by period and fundamental period for
integer tiles of prime-power size. Here we fix the tile and compare
the families selected by its different series. The proofs of the
criterion, exchanges and subgroup restriction are self-contained.

Simultaneous factorizations and their use in lifting constructions
are discussed by [Szabó, §§3–4](https://www.math.bas.bg/serdica/2017/2017-335-360.pdf#page=5).
For cyclic groups see [De Felice, Theorem 2.2](https://www.numdam.org/article/ITA_2006__40_1_29_0.pdf#page=6)
on Hajós factorizations and Krasner companions.
[Cordero, Propositions 5.8–5.9](https://arxiv.org/pdf/2301.13566v1#page=19)
already gives an aperiodic cyclic factor with two periodic partners
having no common period. Here the question is which supplied partners
can be retained by the same alternating series, including the
requirement that the last strict step is a tile period.

## Verification

[Formal scope](FORMAL.md) describes the Lean theorems and the parts
proved on paper. All four finite checks use the Python standard library.
From this directory run

~~~sh
python3 -IB check_maximal.py
python3 -IB check_lifts.py
python3 -IB check_joint.py
python3 -IB check_binary.py
~~~

The [first check](check_maximal.py) enumerates tilings and subgroup
series separately, including every subset through zero of every
abelian group up to order 12 and six specified examples, five of order greater than 12. It checks the
criterion, kernel recovery, gains, order comparison and proper
subgroup formula. The [second check](check_lifts.py) uses the same
direct tiling search to test the relative classification, intersections
and rank distribution. The [third check](check_joint.py) compares
the joint test, least kernels and the recurrence with direct
enumeration, including examples with negative Möbius terms. The second
and third checks read the first file from this directory. The
[fourth check](check_binary.py) verifies generation, periods, tilings,
incompatibility and every single deletion for the sharp binary
examples in dimensions five through twelve.
