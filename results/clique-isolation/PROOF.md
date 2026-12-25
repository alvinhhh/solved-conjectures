# The sum of the clique isolation numbers

## Question

[AFTD, OP-2629](https://rainwangphy.github.io/aftd-platform/problems/#OP-2629) asks for the minimum order of a finite simple graph with prescribed first $k$ clique isolation numbers $a_1\ge\cdots\ge a_k\ge1$. This question was proposed on the list. [Borg and Farrugia, Theorem 1](https://arxiv.org/pdf/2611.37864v1#page=4) answer the underlying realizability question, and their Construction 1 gives the upper bound here.

For $i\ge1$ let $\iota_i(G)$ be the least size of a vertex set $D$ such that the closed neighborhood $N[D]$ intersects every clique of order $i$. Thus $\iota_i(G)=0$ if there is no such clique. Set
$$
 I(G)=\sum_{i\ge1}\iota_i(G).
$$
Only finitely many terms can be nonzero.

**Theorem.** Every finite simple graph satisfies $I(G)\le |V(G)|$. Equality holds precisely for disjoint unions of cliques, including the empty graph. Consequently the requested minimum is $\sum_{i=1}^k a_i$, and the minimizing graph is unique up to isomorphism.

## One deletion for all sizes

The two elementary facts used below are the closed-neighborhood deletion bound and component additivity from [Borg, Fenech and Kaemawichanurat, Lemmas 2.1–2.2](https://arxiv.org/pdf/1812.11098v1#page=3). We give the arguments to show how to sum over the sizes.

Induct on graph order. The empty graph has sum zero. Otherwise choose a vertex $v$ of maximum degree $\Delta$ and put $G'=G-N[v]$. For every $i$, an isolating set for the $i$-cliques of $G'$ together with $v$ isolates the $i$-cliques of $G$. Indeed, any clique missing $N[v]$ is a clique of $G'$. Therefore
$$
 \iota_i(G)\le 1+\iota_i(G').
$$
No clique has more than $\Delta+1$ vertices. The same deletion works at every size, and its cost summed over the relevant sizes is exactly the number of vertices removed. Hence
$$
 I(G)\le \Delta+1+I(G')\le |N[v]|+|V(G')|=|V(G)|.
$$

For each $i$ the isolation number adds over components. A clique is contained in one component, and a vertex in another component cannot help isolate it. On $K_s$ the number is one for $i\le s$ and zero thereafter. Thus unions of cliques attain equality.

Conversely, if the graph is nonempty and equality holds, every term for $1\le i\le\Delta+1$ must have attained its upper bound. In particular $\iota_{\Delta+1}(G)\ge1$. There is a clique of order $\Delta+1$, and it is a component since each of its vertices already has $\Delta$ neighbors there. Removing this component subtracts its order from both $I$ and the graph order. Induction gives the asserted characterization.

## Minimum and uniqueness

Every realization has order at least $\sum_{i=1}^k a_i$. Set $a_{k+1}=0$. Take $a_i-a_{i+1}$ copies of $K_i$ for each $1\le i\le k$, with no edges between copies. The number of components of order at least $i$ telescopes to $a_i$, giving exactly the required isolation numbers. The total order is
$$
 \sum_{i=1}^k i(a_i-a_{i+1})=\sum_{i=1}^k a_i.
$$
Equivalently, draw rows of lengths $a_i$ aligned on the left and join two distinct cells when they lie in the same column.

At this order the full sum inequality must be tight and all later isolation numbers must vanish. The graph is a union of cliques, and the differences $a_i-a_{i+1}$ then force all its component multiplicities. The same minimum works if the whole tail is required to be zero in advance.

## Scope

The simultaneous sum and its equality case are the steps beyond the cited single-size results and construction. A bounded search found no earlier proof of the minimum formula. Priority is unconfirmed. [Lean covers the minimum in both conventions](../../lean/IsoCliqueAnswer.lean). The additional uniqueness statement is proved above.
