# Perfect codes and subgroup series

[Results](README.md) · [Enumeration](COUNT.md) · [Subgroup series](CHAINS.md)

The [72-vertex counterexample](CHAINS.md#the-graph-on-72-vertices)
disproves uniqueness in Wang, Serra, Xu and Zhou, Lemma 5.2.
The [optimal series](OPTIMUM.md) maximizes the lower bound, and the
[distribution formula](DISTRIBUTION.md) counts codes by the series they
return. We give the separate projection argument below.

## The joint projection test

Let $G=\prod_{j=1}^d\mathbb Z/n_j$ and let $S=-S$ generate $G$, with
$0\notin S$. In the Cayley graph with connection set $S$, a perfect code
meets each closed neighborhood once. A total perfect code meets each
open neighborhood once. Put $A=S\cup\{0\}$ in the first case and $A=S$
in the second.

[Cameron, Yap and Zhou](https://doi.org/10.1007/s10623-026-01821-1)
discuss dropping the hypothesis of a single factor divisible by $p$
after [Theorem 4.4, p. 14](https://pure.st-andrews.ac.uk/ws/portalfiles/portal/334451047/Cameron_2026_DCC_Perfect-codes-Cayley-graphs-Abelian-groups_CC.pdf#page=15)
and [Theorem 4.8, p. 16](https://pure.st-andrews.ac.uk/ws/portalfiles/portal/334451047/Cameron_2026_DCC_Perfect-codes-Cayley-graphs-Abelian-groups_CC.pdf#page=17).
Keep their assumption $|A|=p^\ell$ with $p^\ell$ the exact power of $p$
dividing $|G|$.

**Answer.** The single-coordinate necessity fails even if the
coordinate can be chosen after seeing the graph. The necessary and
sufficient replacement tests distinctness of the following tuples as
$s$ ranges over $A$.

$$
        \big(s_j\bmod p^{v_p(n_j)}\big)_{j:\ p\mid n_j}.
$$

With one such factor this is exactly the test in the two theorems. With
several, one can still test canonical integer representatives, as
in the paper. But reduction modulo $p^\ell$ need not give a map of
residue classes independent of the representatives. In the two
presentations below every coordinate actually repeats, so choosing
one representative per value cannot help.

## Two connected examples

Take $P=\mathbb Z/3\times\mathbb Z/3$, $Q=\mathbb Z/2$ and $G=P\times Q$.
The following graphs each have the code $B=\{0\}\times Q$ of the indicated
type.

| Code | Connection set $S$ | Graph |
|---|---|---|
| Perfect | $(P\setminus\{0\})\times\{1\}$ | $K_{9,9}$ with a perfect matching deleted |
| Total perfect | $P\times\{1\}$ | $K_{9,9}$ |

Both connection sets are symmetric and exclude zero. Three times any
$(x,1)$ with $x\ne0$ gives $(0,1)$. Subtracting this element gives all
$(x,0)$, so both graphs are connected. In each case $A$ has nine members
with all nine first components in $P$. From any vertex there is exactly
one step in $A$ that cancels its $P$ component, as required. Also
$|G|=18$, so $3^2$ is the exact 3-part.

An individual coordinate has at most three values. Even a homomorphism
from $G$ to $\mathbb Z/9$ cannot separate the nine members of $A$, since
$6G=0$ and the elements killed by 6 in $\mathbb Z/9$ form a group of
order three.

These examples use known code constructions. After moving the order-two
factor to the front, the closed pair occurs in
[Hafidh, Xia and Zhou, Theorem 3.6, Table 3.2, row 7](https://www.combinatorics.org/ojs/index.php/eljc/article/download/v33i4p17/pdf#page=12)
of the [published article](https://doi.org/10.37236/14502). In their
notation take $p=2$, $q=3$, with coefficient $\alpha_{ij}=0$ at
$(0,0)$ and $1$ elsewhere. For the open pair,
[Zhou, Corollary 3.4](https://arxiv.org/pdf/1601.03471#page=6)
applies because $B$ has index nine and intersects
$S+S=P\times\{0\}$ only at zero. The point here is the failure of
the proposed individual coordinate tests on these presentations.

## Projection and the multiplier argument

Sufficiency of the joint test already follows from Cameron, Yap and
Zhou, [Lemmas 4.2 and 4.6](https://doi.org/10.1007/s10623-026-01821-1).
Take their divisor of $n_j$ to be $p^{v_p(n_j)}$, possibly 1.
Necessity follows from the classical coprime factorization theorem of
[Szabó and Sands, *Factoring Groups into Subsets*, Theorem 3.19](https://doi.org/10.1201/9781420090475),
also stated in [Wang, Serra, Xu and Zhou, Lemma 2.5](https://arxiv.org/pdf/2403.02205v1#page=7).
In a factorization with the indicated coprime sizes one can replace
the code by the complementary subgroup, making $A$ a transversal.
Here is an elementary proof that also supplies the tool used for counting.

Let $G=P\times Q$ be any finite abelian group with
$\gcd(|P|,|Q|)=1$. For a nonempty finite list $a:I\to G$, say that $B$
is a code if for every $x$ there is exactly one $i$ such that $x+a_i\in B$.
Equivalently $(i,b)\mapsto b-a_i$ is a bijection $I\times B\to G$. This
convention agrees with both neighborhood problems, and with a direct sum
$A\oplus B=G$ for a symmetric set of steps. A list with a repeated step
can never work, since any member of $B$ would give a collision.

**Multiplier lemma.** If $B$ is a code, replacing each $a_i$ by $m a_i$
preserves that code whenever $m$ is a positive integer coprime to $|I|$.
See [Szabó and Sands, Theorem 3.17](https://doi.org/10.1201/9781420090475)
and [Deng and Ma, Lemma 2.4](https://arxiv.org/pdf/2610.37167v2#page=4)
for finite groups. The infinite version is also covered by
[Grebík, Greenfeld, Rozhoň and Tao, Theorem 1.2(i)](https://arxiv.org/pdf/2203.01511#page=2)
for translations with counting measure.

It suffices to take $m$ prime. Write $T_u f(x)=f(x+u)$,
$D=\sum_i T_{a_i}$ and $D_m=\sum_i T_{m a_i}$. For $f=1_B$ we have
$Df=1$. Since translations commute, the binomial theorem modulo $m$ gives

$$
 D_m f\equiv D^m f=|I|^{m-1}\pmod m.
$$

The right side is nonzero modulo $m$, so $D_m f\ge1$ everywhere. But
$D(D_m f)=D_m(Df)=|I|$ everywhere. Each term in the sum on the left is
therefore 1 and the translates cover every argument. This proves the
lemma, even for infinite abelian hosts.

**Projection theorem.** When $|I|=|P|$, a code exists exactly when
$i\mapsto (a_i)_P$ is bijective. Then $\{0\}\times Q$ is a code, and
every code contains one point over each $y\in Q$.

Indeed, use the multiplier $|Q|$. It kills the second coordinate and
permutes $P$. The dilated steps must be distinct, so the original first
coordinates exhaust $P$ without repetition. The dilated steps now range
over $P\times\{0\}$, proving the assertion about every code. Conversely
bijectivity gives the code $\{0\}\times Q$ by cancellation.

For the two original questions the Chinese remainder theorem identifies
$P$ with $\prod_{p\mid n_j}\mathbb Z/p^{v_p(n_j)}$ and $Q$ with the
product of the prime-to-$p$ parts. The projection theorem gives exactly
the joint test above.

[HallAnswer.lean](../../lean/HallAnswer.lean) states both tests for any
specified additive isomorphism $G\simeq P\times Q$ and proves the two
counterexamples. [HallCoordinates.lean](../../lean/HallCoordinates.lean)
proves the displayed test directly for every finite product of cyclic
groups, including the coordinate identifications by the Chinese
remainder theorem. [HallShift.lean](../../lean/HallShift.lean)
proves the multiplier lemma and [HallProjection.lean](../../lean/HallProjection.lean)
the projection theorem.
