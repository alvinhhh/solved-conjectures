# Multiplication in class coordinates

For equivalence relations $C,T$ on a nonempty semigroup $S$, the map
$$
                       x\longmapsto ([x]_C,[x]_T)                     \tag{1}
$$
is injective exactly when $C\cap T$ is equality. To be bijective onto the full product, every row must also meet every column. And to multiply coordinates independently, both equivalences must be congruences.

[Problem 6.17](https://arxiv.org/pdf/1503.00915v2#page=33) mentions a coordinatization theorem, citing [Rhodes and Steinberg, Definition A.4.18, p. 612](https://paperman.name/biblio/QTheory.pdf#page=619) for the Rees model. The problem specifies an identity-intersection subquestion but does not prescribe the exact form of the coordinate space. We give a classification for the full product, then a family with **both coordinates nontrivial**, an explicit description of which coordinate pairs occur and a componentwise multiplication law. Here $C$ is c-conjugacy and $T$ denotes either trace on an epigroup or primary closure on any semigroup. See [the general tests](PROOF.md) for notation.

## When every pair of labels occurs exactly once

The following alternatives are exhaustive. In each case one coordinate is forced to be constant. Put $M=S^1$.

| Semigroup | $T$ | Necessary and sufficient condition for (1) to be bijective |
| --- | --- | --- |
| Without zero | Primary closure | Commutative, with $\forall a,b\in S\ \exists t\in M:\ at=bt$ |
| Without zero | Trace | Commutative union of groups, with the same common-multiplier property |
| With zero | Primary closure | The contracted algebra $\mathbb Q_0[S]$ equals its commutator subspace |
| With zero | Trace | Nil, meaning every element has a power equal to zero |

**Proof without zero.** Here $C$ is Otto conjugacy, which contains $T$ by the intertwining equations and transitivity. Thus injectivity forces $T$ to be equality. Primary closure is equality exactly when every pair of elements commutes. For trace, the primary inclusion also forces commutativity, and $a\sim_{tr}a''$ forces every element to belong to a subgroup. Conversely, for a commutative union of groups the group-part criterion in [Theorem 4.5(6)](https://arxiv.org/pdf/1503.00915v2#page=14) gives equality. Surjectivity now requires universal Otto conjugacy, exactly the common-multiplier property in the commutative case. The positive integers with maximum give an infinite example with no absorbing element.

**Proof with zero.** The c-class of zero is a singleton. To meet every column there can be only one column, so $T$ must be universal. For trace this is equivalent to nil by [Theorem 5.9](https://arxiv.org/pdf/1503.00915v2#page=28). Indeed the identity $exe=e$ there for all idempotents $e$ and all $x$ forces $e=0$. For primary closure, collapsing the basis vector of zero in the commutator quotient leaves a basis indexed by the components other than the component of zero. Thus universality is the stated contracted-algebra test, also [Mesyan and Vaš, Corollary 12](https://arxiv.org/pdf/1502.03766#page=6). It implies nil, since $(uv)^m=0$ implies $(vu)^{m+1}=0$ and the chain from zero is finite.

In **every nil semigroup**, $C$ is equality. In (1) of [the general tests](PROOF.md), admissible witnesses $u,v$ for $a,b$ with $a\ne0$ imply $a(uv)^i\ne0$ for all $i\ge1$, by successive admissibility and commutation of $uv$ with $a$. If either witness belongs to $S$, its product with the other lies in $S$ and is nilpotent. Hence both witnesses are an adjoined identity and $a=b$. This also covers the zero pair separately. Thus all four alternatives suffice. In these cases the singleton and equality quotients are semigroups and (1) is an isomorphism. The null-semigroup case of c-equality already occurs in the discussion after [Theorem 5.3](https://arxiv.org/pdf/1503.00915v2#page=26).

The primary alternative with zero has no nonsingleton **finite** examples. Indeed, universal primary closure requires $S=S^2$ since a point outside $S^2$ is isolated. A finite nil semigroup is nilpotent. In any word of length greater than $|S|$, two nonempty prefix products coincide, say $p=pq$ for a nonempty intervening product $q$. Iterating gives $p=0$. So $S=S^2$ forces $S=\{0\}$. For an infinite example, specialize the dense-order construction of [Mesyan and Vaš, Example 13](https://arxiv.org/pdf/1502.03766#page=7) to the rationals. Take the zero and all strict matrix units $e_{ij}$ for rationals $i<j$, with $e_{ij}e_{jk}=e_{ik}$ and mismatched products zero. Each $e_{ij}$ factors through a rational strictly between $i,j$, with reverse product zero. Thus primary closure is universal. On a finite chain with at least two indices the property fails, since a unit between adjacent indices cannot factor through a third index.

## A semigroup with two effective coordinates

Let $A,B$ be monoids with zero. Suppose that $T$ is equality on $A$ and $C$ is equality on $B$. For the trace option suppose both monoids are epigroups. Let
$$
                  \pi:A\to A/C,\qquad \sigma:B\to B/T
$$
be the class maps. Suppose further that $C$ on $A$ and $T$ on $B$ are congruences.

**Coordinatization theorem.** In $S=A\times B$ the map (1) gives a semigroup isomorphism onto
$$
 \left\{((i,b),(a,j))\in ((A/C)\times B)\times(A\times(B/T)):
                     i=\pi(a),\quad j=\sigma(b)\right\}.             \tag{2}
$$
The two coordinates are exactly the c-class and the $T$-class. The product of records with entries $(i,b,a,j)$ and $(i',b',a',j')$ has entries
$$
                            (ii',bb',aa',jj').
$$
Equivalently this is a fibre product over $(A/C)\times(B/T)$ using the maps $(i,b)\mapsto(i,\sigma(b))$ and $(a,j)\mapsto(\pi(a),j)$. It is a union of complete rectangles. At $(i,j)$ one may pair any row $(i,b)$ with $\sigma(b)=j$ and any column $(a,j)$ with $\pi(a)=i$.

**Proof.** On the direct product both relations hold coordinatewise. For c-conjugacy, test left multipliers of the form $(z,0)$ and $(0,z)$ to obtain admissibility in each component, using the annihilator convention even for zero. Conversely nonzero in the product means nonzero in at least one component, so admissibility in each component suffices. The monoid identities allow all witnesses to be paired. For primary closure project a sequence of swaps to each factor. Conversely change one factor at a time, using the swap of $x$ with $1$ to keep the other fixed. For trace, a common sufficiently large power belongs to a product of subgroups, and the witnesses in Theorem 4.5(4) can be projected or paired. Thus $[a,b]_C$ is specified by $(\pi(a),b)$ and $[a,b]_T$ by $(a,\sigma(b))$. Each allowed pair recovers the unique element $(a,b)$. The congruence assumptions give the displayed product.

## Explicit rectangles of arbitrary size

Take $A$ to be any bounded meet-semilattice with distinct $0,1$ in which two nonzero elements have nonzero meet. A chain is an example. Both choices of $T$ are equality. Its c-label $\pi$ is $0$ on zero and $1$ elsewhere. Indeed two nonzero elements $a,a'$ have witness $aa'$ both ways, and zero stands alone. This label is a homomorphism to the two-element meet-semilattice.

Take $B$ to be the strict matrix units on any linearly ordered set $J$ with zero and a new identity. Every nonidentity element has square zero. The nil argument works for any pair of admissible witnesses except when both are $1$, so c-conjugacy is equality. The trace labels are $1$ and the ideal of all nonunits. For primary closure the labels are
* the singleton of $1$,
* the set containing $0$ and all $e_{ij}$ for which there exists $i<k<j$,
* one singleton for each $e_{ij}$ with no intervening index.

Indeed products of two nonunits can only be zero or a matrix unit of the indicated form with an intervening index. Every such matrix unit is adjacent to zero. The other swaps, involving the identity, change nothing. The nonsingleton candidate is an ideal, hence gives a Rees congruence even if it is a singleton. Thus both quotient maps in (2) are homomorphisms. Within a rectangle the numbers of rows and columns are $|\sigma^{-1}(j)|$ and $|\pi^{-1}(i)|$. Taking a three-element chain for $A$ and three indices for $J$ already gives a $2$ by $2$ rectangle for primary closure and a $4$ by $2$ rectangle for trace. Both relations are proper and both are nontrivial. Chains with arbitrarily many positive elements and larger sets of indices give unbounded rectangle sizes.

This last construction uses semigroup quotients throughout. An injective pair of set labels on a general semigroup need not have this feature.
