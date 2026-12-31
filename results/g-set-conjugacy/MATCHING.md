# A polynomial test on explicit actions

Assume the group action is given as a table, and the two equivariant maps by their value lists. Write $N=|X|$ and $k=|G|$. We give a polynomial decision and witness algorithm for [the decorated image theorem](PROOF.md). It needs neither the subgroup lattice nor a search through the endomorphism monoid.

## Local states

Use the functional graphs on the orbits **inside the two images**, with the full incoming fibres in $X$ still available for tests. For a source orbit $U$ choose $y_U\in U$. A state from $U$ to a target orbit $V$ is a candidate equivariant bijection $h:U\to V$. Try every $z\in V$ as the image of $y_U$. It gives such a bijection exactly when $G_z=G_{y_U}$, in which case $h(gy_U)=gz$ determines it completely.

Keep a state only when the fibre families at $y_U,z$ agree. To check inclusion from left to right, for each $x$ with $a(x)=y_U$ look for some $t$ with $b(t)=z$ and $G_x\le G_t$. Use the reverse comparison for the other inclusion. These tests are exact because the families are downward closures. Equivariance propagates equality over the whole orbit. There are at most $N^2$ states.

## Trees

Mark the cycles and remove their edges, leaving trees directed toward their roots. Write $P$ for a child of $U$ in this forest, and $Q$ for a child of $V$. For a surviving state $h$ join $P$ to $Q$ if there is a feasible child state $l:P\to Q$ with
$$
                         h(a(y_P))=b(l(y_P)).
$$
Again one point suffices by equivariance. Declare $h$ feasible if the resulting bipartite graph has a perfect matching, including the empty matching. Process the states from leaves upward, for instance by increasing sum of the two subtree heights. Do this test also at cycle vertices, still omitting cycle edges.

By induction a feasible state extends to an isomorphism of its two decorated rooted trees. Any such extension must pair the children by a matching. Conversely, matched children have independent subtrees, and the displayed equality supplies the only missing edge of each subtree.

## Cycles and components

For each pair of components require equal cycle lengths. Fix a starting source cycle vertex and try the possible target cycle vertices and feasible starting states. If $U,V$ have successors $U',V'$ on these cycles then the state on the next pair is forced to be
$$
                      h'= b|_V\circ h\circ (a|_U)^{-1}.
$$
Indeed both cycle edges are onto maps of orbits, and sizes cannot decrease strictly all the way around a finite cycle. Check that each consecutive state is feasible, and require the original state on return. This includes the test for a loop. By the tree result, one successful traversal is equivalent to a component isomorphism. Finally form the bipartite graph of successful component pairs and test it for a perfect matching. Empty images pose no exception.

Retain the successful state and matching choices. Reading them back gives the image bijection. For each outside orbit read a preimage witness from the local inclusion tests, transporting along the action if necessary, as in [the extension proof](PROOF.md). This gives both ambient endomorphisms.

For example, an intentionally loose bound is $O((k+1)(N+1)^8)$ elementary table operations. Build stabilizer bit lists and orbit maps directly. Each state compares at most $N^2$ pairs of stabilizers. For its child graph one can scan at most $N^2$ child pairs and at most $N^2$ states per pair, then use at most $N$ augmenting paths taking $O((N+1)^2)$ steps each. There are at most $N^2$ component pairs, at most $N^2$ starting states per pair, at most $N$ propagation steps per start and at most $N^2$ candidate states to compare on at most $N$ points at a step. One last matching and the extension choices fit the same bound. This is a bound for explicit tables. It does not estimate complexity for a group specified by generators acting on a succinctly represented set.

## Which trims occur?

There is also a finite class enumeration using [the trim theorem](PROOF.md). Take one representative of each isomorphism type of a finite $G$-set $T$ that embeds equivariantly into $X$, and on it take one representative of each equivariant isomorphism type of map $c:T\to T$ equal to its own trim. Both lists are finite. Keep the pair precisely when each unused orbit of $X$ admits a $G$-map to **some orbit of $T$**. This last test is independent of the embedding, since embeddings consume the same multiplicities of orbit types. Equivalently, each unused point stabilizer is contained in a conjugate of some point stabilizer of $T$.

The number of kept pairs is the number of natural-conjugacy classes. In fact, if the trim came from a map on $X$, each discarded orbit had a map over its target to a retained predecessor by inclusion of stabilizers there. Conversely, identify $T$ with its image in $X$ and on each unused orbit extend the map by first mapping that orbit into $T$ as above and then applying $c$. No new image point is created. At each image point the new predecessor stabilizers are dominated by old ones. Thus the original $T$ can be chosen as the trim, allowing ties. Distinct isomorphism types give distinct classes. For $T$ empty the test passes exactly when $X$ is empty. This enumeration need not have polynomial cost.
