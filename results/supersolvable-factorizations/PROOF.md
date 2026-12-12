# Separating the blocks of an ordered factorization

[Question and sources](README.md) · [Lean statement](../../lean/DisjointCover.lean)

Let $G$ be finite and suppose multiplication is a bijection from $A_1\times\cdots\times A_k$ to $G$. Write $m_i=|A_i|$. We suppose $k\ge3$ and every $m_i>1$. The $A_i$ can overlap.

**Translation theorem.** There exist $t_0,\ldots,t_k\in G$ such that the sets

$$
B_i=t_{i-1}^{-1}A_i t_i,\qquad 1\le i\le k,
$$

are pairwise disjoint. These sets still factor $G$ uniquely, in the same order and with the same sizes.

The second assertion holds for every choice of the shifts. Indeed, each coordinate map is bijective and the product of the new coordinates is

$$
t_0^{-1}(a_1\cdots a_k)t_k .
$$

The outer multiplication is a permutation of $G$. This is the usual [two-sided transformation of a logarithmic signature](https://duepublico2.uni-due.de/servlets/MCRFileNodeServlet/duepublico_derivate_00028110/svaba_dissertation.pdf#page=26).

## Four or more factors

Set $t_0=1$. When $t_1,\ldots,t_{i-1}$ have been chosen, let $U$ be the union of the earlier blocks $B_j$. A collision with $u\in U$ requires

$$
t_i=a^{-1}t_{i-1}u
$$

for some $a\in A_i$. At most $m_i|U|$ choices are forbidden.

The product of at least three integers each at least two strictly exceeds their sum. For three twos this is $8>6$. Increasing any entry increases the product by more than the sum, and adjoining a two preserves the strict inequality. Consequently

$$
|U|\le\sum_{j<i}m_j\le\sum_{j\ne i}m_j
   <\prod_{j\ne i}m_j=|G|/m_i .
$$

At every step we can choose a shift avoiding the earlier blocks. This proves the assertion for $k\ge4$.

## Three factors

Write the factors as $A,B,C$. Choose distinct $a,a'\in A$ and arbitrary $b\in B$, $c\in C$. Put

$$
d=a^{-1}a'bc,\qquad D=d^{-1}Bc,\qquad E=c^{-1}C .
$$

The sets $D$ and $E$ are disjoint. Otherwise $d^{-1}yc=c^{-1}z$ for some $y\in B$, $z\in C$. Multiplying on the left by $ad=a'bc$ gives $ayc=a'bz$, contradicting uniqueness because $a\ne a'$.

We now seek $v$ such that $vAd$ avoids $D\cup E$. A forbidden $v$ arises as $q(xd)^{-1}$ for $x\in A$, $q\in D\cup E$. The number of pairs is

$$
|A|(|B|+|C|)\le |A||B||C|=|G|
$$

since $|B|,|C|\ge2$. The inequality need not be strict. But the same forbidden value $v_*=(a'd)^{-1}$ occurs twice. Indeed

$$
v_*ad=d^{-1}bc\in D,\qquad v_*a'd=1\in E .
$$

The pairs have distinct first coordinates. The number of forbidden shifts is therefore **strictly smaller** than $|G|$, even if $|B|=|C|=2$. Choose any allowed $v$. The three blocks are $vAd,D,E$, corresponding to $(t_0,t_1,t_2,t_3)=(v^{-1},d,c,1)$. This finishes the translation theorem.

## Supersolvable groups

We include a proof of the [ordinary factorization result](https://arxiv.org/pdf/2102.08605v6#page=10) to specify the exact input needed above.

A finite supersolvable group has a series from the identity to the group in which every term is normal in the full group and successive factors are cyclic. This series can be refined to prime-order factors. Each intermediate subgroup of a finite cyclic factor is characteristic in that factor, so its preimage remains normal in the full group. Quotienting by successive terms gives a tower of surjections to the trivial group with prime-order kernels. Conversely the kernels of the composite maps in such a tower give a normal series with prime-order, hence cyclic, factors. Each fiber of a surjection is a coset of its kernel. This explains the tower and fiber formulation in [DisjointBasic](../../lean/DisjointBasic.lean).

Allow sizes one in the following induction. Given any ordered list of positive integers with product $|G|$, we construct an ordinary factorization along the tower. For the trivial group every requested size is one. Use singleton identity blocks, with empty product equal to the identity.

For a step $f:G\to Q$ with kernel of prime order $p$, some $m_j$ is divisible by $p$. Replace $m_j$ by $m_j/p$ and keep every other size in place. The new product is $|Q|$, so induction gives an ordered factorization of $Q$.

Choose a section of $f$. Lift every block except the $j$th using that section. For the $j$th use the full inverse image. The section is injective and every fiber has size $p$, so all sizes are correct. Given $g\in G$, factor $f(g)$ in $Q$. This fixes every lift except the $j$th. If the products of the lifted blocks before and after it are $P$ and $S$, the missing element must be $P^{-1}gS^{-1}$. Its image is precisely the prescribed $j$th element. Thus every $g$ occurs. Since the number of tuples equals $|G|$, each occurs once.

Returning to the hypotheses of [Question 7](https://arxiv.org/pdf/2311.07061v2#page=8), apply the translation theorem to this factorization. This gives the required complete factorization for every prescribed order of the sizes.

## Correspondence with the formal proof

[DisjointRoom](../../lean/DisjointRoom.lean) and [DisjointGreedy](../../lean/DisjointGreedy.lean) also handle triples greedily whenever the first two sizes are not both two. [DisjointTriple](../../lean/DisjointTriple.lean) proves the general three-block construction above and [DisjointCollision](../../lean/DisjointCollision.lean) proves the strict counting step. A translated block is specified by inclusion of every translated element and equality of sizes. The inclusion is automatically equality because translation is injective. The recursive relation `Shifted` starts with the left multiplier $t_0^{-1}$ and passes the inverse of each new right multiplier to the next block.

[DisjointOrdinary](../../lean/DisjointOrdinary.lean) and [DisjointLift](../../lean/DisjointLift.lean) construct an ordered cover. [DisjointUnique](../../lean/DisjointUnique.lean) counts choice lists and uses equality of finite cardinalities to establish uniqueness. [DisjointAnswer](../../lean/DisjointAnswer.lean) combines these arguments.
