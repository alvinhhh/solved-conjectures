# Prescribing class incidences

A semigroup with two class coordinates need not have the rectangular structure of [the direct product construction](RECTANGLES.md). In fact the same finite monoid can encode an arbitrary finite bipartite graph for **both** versions of [Problem 6.17](https://arxiv.org/pdf/1503.00915v2#page=33).

**Theorem.** Let $F\subseteq R\times D$ be any bipartite incidence relation. There exists a monoid $S$ with zero satisfying $s^2=s^3$ for every $s\in S$, with the following properties.

* All three relations $C=\sim_c$, $P=\sim_p^*$ and $T=\sim_{tr}$ are congruences. Both $C\cap P$ and $C\cap T$ are equality.
* There are distinct rows $U_i$ of $C$ indexed by $i\in R$ and distinct columns $V_d$ of $P$ indexed by $d\in D$. Write $W_d$ for the $T$-class containing $V_d$. These $W_d$ are also pairwise distinct. For each $i,d$, both $U_i\cap V_d$ and $U_i\cap W_d$ are singletons if $(i,d)\in F$ and empty otherwise.
* For finite input the construction has $9+4|R|+3|D|+2|F|$ elements.

Thus the prescribed graph is an **induced** subgraph of the full class incidence graph. Auxiliary classes are allowed. Both coordinate maps are semigroup isomorphisms onto their respective images with componentwise multiplication.

## The monoid

Let $A$ be the meet-semilattice with a chain $0<q<1$ and an element $a_d$ strictly between $q$ and $1$ for each $d\in D$. Distinct $a_d$ are incomparable and meet in $q$. In particular the meet of any two positive elements is positive.

Take a monoid $B$ with zero, identity, a symbol $y$, and two symbols $x_i,z_i$ for each $i\in R$. Among pairs of nonunits the only nonzero products are
$$
                                x_i y=z_i .
$$
All triple products of nonunits vanish, so the operation is associative. For $H\subseteq R$ put
$$
                       B_H=\{0,1,y\}\ \cup\ \{x_i,z_i:i\in H\}.
$$
These are submonoids. Form the following submonoid of $A\times B$.
$$
       S=\{(a,b):a\in A,\ b\in B_{H_a}\},\qquad
       H_0=H_q=R,\quad H_1=\varnothing,\quad
       H_{a_d}=\{i:(i,d)\in F\}.
$$
Indeed $a\mapsto H_a$ reverses order, so the slice at a meet contains both original second-coordinate submonoids. The identity is $(1,1)$ and the zero is $(0,0)$. Counting the two full slices, the top slice and the $D$-slices gives the stated size.

## Three quotient maps

Let $\epsilon(a)$ be zero at $0$ and one elsewhere. Write $\tau(b)$ for the label distinguishing $1$ from the nonunits. Write $\rho(b)$ for the Rees quotient that identifies just the elements of $\{0\}\cup\{z_i:i\in R\}$ with zero. The following maps, with codomains restricted to their images, give the indicated classes exactly.
$$
     C:(a,b)\mapsto(\epsilon(a),b),\qquad
     P:(a,b)\mapsto(a,\rho(b)),\qquad
     T:(a,b)\mapsto(a,\tau(b)).
$$
Each is a homomorphism by its definition. We verify identification of the kernels.

For $C$ use the [annihilator convention](PROOF.md) in every factor, allowing any witness on a zero side. Under this convention witnesses in $S$ project to admissible witnesses in $A$ and $B$. Indeed every left multiplier $(a,0)$ and $(0,b)$ belongs to $S$, so nonzero left multiples in each factor can be tested separately. In $A$, the zero is alone and the positive elements are c-conjugate, witnessed by $q$. In $B$, the nonunits form a nil ideal and the admissibility of each round trip forces both witnesses to be $1$ for any nonzero source. Thus $C$ on $B$ is equality, as in [the nil argument](RECTANGLES.md). Conversely when the $C$ labels agree, the common witness $(q,1)$ works in both directions. It intertwines because the meets with $q$ agree, and multiplying any nonzero pair by $(q,1)$ leaves it nonzero.

For $P$, the displayed quotient is commutative because every product of nonunits of $B$ becomes zero under $\rho$. Hence every primary step preserves the label. At a fixed $a$, each included $z_i$ comes with $x_i$, so that
$$
                (a,x_i)(a,y)=(a,z_i),\qquad
                (a,y)(a,x_i)=(a,0).
$$
These swaps connect the entire zero fibre. All other fibres are singletons.

For $T$, the quotient is a semilattice, whose trace relation is equality. Projecting the two intertwiners and their two product identities from [Theorem 4.5(4)](https://arxiv.org/pdf/1503.00915v2#page=14) proves necessity. Conversely all elements with the same label have the same square, which is their group part. This gives trace conjugacy by the same theorem.

## The prescribed pairs

Both pairs of maps recover $a,b$ directly. Take $U_i$ to be the row with label $(1,z_i)$, $V_d$ the column with label $(a_d,\rho(0))$, and $W_d$ the column with label $(a_d,\tau(0))$. They exist even at isolated vertices, thanks to $(q,z_i)$ and $(a_d,0)$. The only candidate at either intersection is $(a_d,z_i)$, which belongs to $S$ exactly at an edge.

In particular a two-by-two graph with one edge missing rules out any general decomposition into disjoint complete bipartite components. Such an induced three-edge pattern is impossible in a union of complete rectangles with disjoint row sets and disjoint column sets, even if auxiliary vertices are added.
