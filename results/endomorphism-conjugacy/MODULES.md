# Arbitrary linear maps

Let $R=F[t]$ for a field $F$, and write maps on the right. An endomorphism $a$ of a vector space $V$ defines an $R$-module $V_a$ by $xt=xa$. Let
$$
                      M_a=tV_a
$$
denote the image with its induced action. This definition is intrinsic to the linear map and makes sense at any dimension.

## What has to be compared

For [Problem 8.4](https://arxiv.org/pdf/1301.1568v3#page=39), the complete invariant of c-conjugacy is **the mutual-embedding class of $M_a$**. Equivalently the two image modules have the same isomorphism types of submodules. Natural conjugacy asks for $M_a\cong M_b$, whereas unit conjugacy asks for $V_a\cong V_b$.

Indeed the algebra of a vector space has the single constant zero and is an independence algebra. Its image-system morphisms are precisely the $R$-linear maps. Reflection of zero is injectivity. Use the [image theorem](PROOF.md), including its extension of a map given only on the image. Containment of each image type among the other's submodule types is equivalent to mutual embeddability by composition. Opposite multiplication changes the c-test to **mutual surjections**.

One can also test an embedding using a presentation. Take any free presentation $R^{(J)}/L$ of $M_a$, allowing $J$ infinite. There must be vectors $w_j\in M_b$ such that the finite relations $\sum_j r_jw_j=0$ hold exactly for coefficient families $(r_j)\in L$. This follows by taking the kernel of the map from the free module. Merely realizing each finite subset of requirements separately is not the test. Below we give numerical invariants in two substantial cases.

## Direct sums of cyclic torsion modules in any dimension

Suppose both images are direct sums of cyclic torsion modules. Split each summand by the Chinese remainder theorem. Write $M_p$ for the $p$-primary component of a module $M$, for $p$ monic irreducible. Then
$$
            M_p=\bigoplus_{i\ge1}(R/(p^i))^{(\kappa_{p,i})}.
$$
The multiplicities can have arbitrary cardinality. Put
$$
  r_{p,n}(M)=\dim_{R/(p)}\big((p^{n-1}M_p)\cap\ker p\big)
            =\sum_{i\ge n}\kappa_{p,i}\quad(n\ge1).
$$
Here $\ker p$ is the kernel of multiplication by $p$. The equality follows because a cyclic primary summand of length $i$ contributes its one-dimensional socle exactly when $i\ge n$.

**Criterion.** An embedding $M\hookrightarrow N$ exists exactly when $r_{p,n}(M)\le r_{p,n}(N)$ for every $p,n$. Thus c-conjugacy in this family is equality of the cardinals for the two **images**. If starting with a cyclic decomposition of the full modules, leave all the $p\ne t$ summands alone and shorten each $t$-primary summand by one, discarding lengths zero.

Necessity is by restriction. For sufficiency fix $p$. Let $I_i,J_i$ index the source and target summands of length $i$. We need an injection of source indices into target indices that never shortens a length. Each match $i\le j$ then gives the embedding by multiplication by $p^{j-i}$ into $R/(p^j)$.

For every infinite $J_j$ partition it into pieces $J_j^{(n)}$ indexed by positive integers, each of size $|J_j|$. If there is any infinite $J_j$ with $j\ge n$, assign $I_n$ injectively into the union of $J_j^{(n)}$ over all such $j$. Its cardinality equals the whole target tail, since the union of the finite sets in the tail is at most countable. Thus the stated inequalities suffice, even for singular cardinals, and different $n$ use disjoint pieces.

The remaining lengths, if any, form a final interval in the positive integers, on which all the $J_j$ are finite and unused. If the nonempty levels there are unbounded, every target tail there is countably infinite. Enumerate the remaining source indices and assign each an eligible unused target in turn. Otherwise only finitely many source and target indices remain in that interval. Assign sources in decreasing order of length. At each assignment the tail bound leaves a target, since all previous assignments in that interval came from the same source tail. Finally take the direct sum over all labels and indices.

For instance, let $M$ have countably many summands $R/(t^2)$ and let $N=M\oplus R/(t)$. They have identical tail cardinals but are not isomorphic, since $M[t]=tM$ while $N[t]\ne tN$, with brackets denoting the kernel. They are realized as images by increasing each block size by one in the full modules, on spaces of the same countably infinite dimension. Thus even for cube-zero operators c-conjugacy can be strictly weaker than natural conjugacy.

For locally finite operators on countable-dimensional spaces over **any** field we can dispense with the cyclic-sum assumption. The [ordinal criterion](ORDINAL.md) gives the exact transfinite version, including the need for limit stages.

## Reversing multiplication really matters

In each example below the two modules have the same countably infinite $F$-dimension, and each is isomorphic to its own image under multiplication by $t$ since $t$ is injective. Transport the two actions to one vector space.

* Put $B=R^{(\mathbb N)}$ and $C=B\oplus R/(t-1)$. There is a surjection $B\to C$ using one free generator for the last summand and reindexing the rest. Projection works in reverse. There is no embedding $C\to B$, since $B$ is torsion-free.
* Put $D=F[t,t^{-1}]^{(\mathbb N)}$ and $E=D\oplus R$. There are embeddings both ways, since a spare Laurent summand can hold $R$. There is no surjection $D\to E$, since multiplication by $t$ is surjective on $D$ and hence on any quotient, but fails to be surjective on $E$.

So neither two-way test implies the other at infinite dimension. No numerical classification of arbitrary non-torsion modules is assumed.
