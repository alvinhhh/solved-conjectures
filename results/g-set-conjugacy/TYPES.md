# Counting with a single orbit type

Suppose $X$ is a disjoint union of $n$ copies of a finite transitive $G$-set $U$, with $G$ finite. Let $W=\operatorname{Aut}_G(U)$ and $q$ be the number of conjugacy classes of $W$. For $U=G/H$, this is the class number of $N_G(H)/H$. Indeed an equivariant bijection is right multiplication on coset representatives by a normalizing element, with inverse used if one wants a group isomorphism under ordinary composition.

The natural-conjugacy class count depends only on $n,q$. In particular it is the same for two regular actions of groups with the same class number repeated the same number of times.

## The orbit graph and its colors

Each arrow between two orbits is bijective. All incoming stabilizers above any target point equal its own stabilizer. By the [trim theorem](PROOF.md), a vertex with an initial predecessor in a trimmed graph has exactly one predecessor, that initial vertex. This property also suffices for the graph to be its own trim.

After identifying each orbit with $U$, each edge carries an element of $W$. Around a directed cycle, compose these edge maps in traversal order to obtain the first-return permutation of $U$. Moving the starting point conjugates it. So does any equivariant isomorphism of the system. Conversely a graph isomorphism matching these conjugacy classes lifts to an equivariant one. At one vertex of each cycle choose a bijection conjugating the two return maps. Propagate it along the cycle by the edge equations. The conjugacy equation is precisely consistency on return. Every remaining vertex has a unique choice given the bijection on its successor, since both edge maps are invertible. All assignments of cycle classes occur, by placing a representative on one edge per cycle and identities elsewhere.

Thus the objects to count are unlabelled trimmed functional digraphs, with one of $q$ colors per cycle. Every nonempty one on at most $n$ vertices can be realized on $X$ by [the unused-orbit criterion](MATCHING.md).

## Ordinary generating functions

For a series $D(z)=\sum_{j\ge1}d_jz^j$ of object counts write
$$
                      M(D)=\prod_{j\ge1}(1-z^j)^{-d_j}.
$$
This counts multisets, by choosing the multiplicity of each type independently. All series below are formal. Size counts orbits.

Let $B$ count branches whose first vertex is noninitial and off the cycle, with its edge toward the parent omitted. That vertex either has a single initial child or a nonempty multiset of noninitial children. A cycle vertex already has an incoming cycle edge, hence can have any multiset of noninitial branches and no initial branch. Thus
$$
                    B=z^2+z(M(B)-1),\qquad A=z M(B),
$$
where $A$ counts a cycle vertex with its attached forest. The coefficient of $z^j$ in $B$ is determined by earlier coefficients.

Let $C$ count connected objects. Then, writing $\varphi$ for Euler's totient,
$$
             C=q\sum_{d\ge1}\frac{\varphi(d)}{d}
                       \sum_{s\ge1}\frac{A(z^d)^s}{s}.
$$
To see this, on a cycle of length $l$ consider a rotation of order $d$ dividing $l$. Its fixed arrangements repeat a string of length $s=l/d$ exactly $d$ times. They have series $A(z^d)^s$. There are $\varphi(d)$ such rotations. Averaging over all $l$ rotations counts each orbit once, since its size times its stabilizer size is $l$. Multiply by $q$ for the cycle color. The orientation is prescribed by the arrows.

For $n>0$ the answer is
$$
                         [z^n]\frac{M(C)-1}{1-z}.
$$
The multiset chooses the components, subtraction removes the empty trim, and the final factor sums the possible trim sizes. For $n=0$ the answer is one. At sizes $1,2,3$ the values are respectively
$$
                 q,\qquad 2q+\binom{q+1}2,\qquad
                 4q+\binom{q+1}2+q^2+\binom{q+2}3.
$$
For example, the checks on two free $C_2$ orbits and three trivial orbits both give seven.

More generally, if the distinct orbit types of $X$ have pairwise incomparable stabilizers under inclusion up to $G$-conjugacy, an equivariant endomorphism cannot change orbit type. The monoid is the direct product of the single-type monoids, the four witness equations hold coordinatewise, and the counts multiply.
