# Maximal separation inside a single Otto class

Write maps on the right. On a set of infinite cardinality $\kappa$, a shift equivalence between maps $a,b$ consists of maps $g,h$ and a positive integer $m$ such that

$$
ag=gb,\qquad bh=ha,\qquad gh=a^m,\qquad hg=b^m.
$$

This is $\sim_w$ in [Araújo et al., (1.9)](https://arxiv.org/pdf/2301.04252v3#page=4). The first two equations by themselves give Otto conjugacy $\sim_o$. For total maps on a set of at least two points, $\sim_o$ agrees with $\sim_c$ because the full monoid has no zero.

**Theorem.** In each of the following families there are $2^\kappa$ connected maps on a common set of size $\kappa$, all in a single Otto class and pairwise inequivalent under $\sim_w$.

1. Maps with a prescribed cycle length $\ell\ge1$.
2. Maps with a double ray and no cycle.
3. Maps with neither a cycle nor a double ray.

The chosen maps in each family have rank $\kappa$ at every positive power. In particular the separation persists even if the Otto comparison is refined by requiring all corresponding powers to be $\mathcal D$-related or $\mathcal J$-related. Here connected means that the undirected graph of the map is connected. A double ray is a doubly infinite orbit with distinct vertices.

## Construction

For an ordinal $\lambda$, let $T_\lambda$ be the tree of finite strictly decreasing sequences of ordinals below $\lambda$, directed by deleting the last entry. The empty sequence is the root. There is no infinite descending sequence of ordinals, so there is no infinite path away from this root. Define the height at a vertex by taking the supremum of the heights of its immediate predecessors plus one, with empty supremum zero. More precisely,

$$
d(v)=\sup_{u\mapsto v}\big(d(u)+1\big).
$$

In this tree a nonempty sequence has height its last entry and the root has height $\lambda$.

Use the following sets $C$ of distinguished vertices with the indicated map on them.

- In the first family use a cycle of length $\ell$ containing $x_0$, with a ray $x_n\mapsto x_{n-1}$ for $n\ge1$.
- In the second family use $x_n\mapsto x_{n+1}$ for all integers $n$.
- In the third family use $x_n\mapsto x_{n+1}$ for $n\ge0$.

In each case $C$ is forward invariant. Regard $\kappa$ as its initial ordinal. Use labels $\lambda_\xi=\omega\cdot(\xi+1)$ for $\xi\le\kappa$. These are distinct nonzero limit ordinals, each of cardinality at most $\kappa$. Given $A\subseteq\kappa$, use precisely the labels indexed by $A\cup\{\kappa\}$. At each $x_n$ with $n\ge1$ and for each selected label $\lambda$, attach a fresh copy of $T_\lambda$ with its root at distance $n$ from $x_n$. Thus the root maps along a path of length $n$ to $x_n$. The internal vertices of this path are new, have a single predecessor and are used by no other attachment. Every vertex outside $C$ reaches it in finite time.

The result has size exactly $\kappa$ by the permanent label $\lambda_\kappa$ and the bound on finite sequences. Transport it to any fixed set of that size. It has the indicated orbit type and is connected. The permanent tree supplies $\kappa$ vertices in the range of each fixed power, since every one-entry sequence ending at an ordinal at least that large has a sufficiently long extension. The $\mathcal D$ and $\mathcal J$ statements follow since both relations on full transformations are equality of image cardinality. For example, biject the images, keeping the kernel of the first map and giving the intermediate map the image of the second. Equal kernels give $\mathcal R$ by postcomposition and equal images give $\mathcal L$ by choosing representatives and precomposing.

There are intertwiners both ways between any two members of a family. Keep $C$ fixed and map each attachment to the permanent attachment at the same $n$, using the identity along the path and inclusion of decreasing sequences. These intertwiners need not satisfy the last two equations of shift equivalence.

## Recovering the labels at finite lag

Suppose $a,b$ come from the same family, with distinguished sets $C_a,C_b$ and vertices $x_n,y_n$. Assume $g,h,m$ witness shift equivalence. Then for all sufficiently large positive indices there are fixed integers $p,q$ with

$$
x_ng=y_{n+p},\qquad y_nh=x_{n+q}.
$$

In the second and third families this follows by following the forward orbit of the image of the vertex at index zero until it reaches the distinguished ray. In the first family the vertices of $C$ are exactly those admitting an infinite backward history. Intertwiners preserve this property, so they send $C$ into $C$. For $n>m$ the vertex $x_ng$ cannot lie on the cycle, since $h$ sends cyclic points to cyclic points while $x_ngh=x_{n-m}$ is off the cycle. The ray has a unique predecessor in $C$ at every positive index. This gives the claimed eventual translation, and likewise for $h$.

Fix a label $\lambda$ used by $a$. Choose $n$ sufficiently large and put $r=\lfloor n/2\rfloor>m$. Let $z$ be the vertex at distance $r$ from $x_n$ along the corresponding attachment. Put $w=zg$. We have

$$
wb^r=y_{n+p},\qquad wh=za^m\notin C_a.
$$

Let $\delta\le r$ be the first time $w$ hits $C_b$, at $y_j$. Since the next $r-\delta$ steps end at $y_{n+p}$, we have $|j-(n+p)|\le r-\delta$. In the first family a point reaching such a positive ray index cannot have started on the cycle. Hence $j\ge n+p-r$ tends to infinity and $y_jh\in C_a$. Applying $h$ shows that $\delta\ge r-m$, the first hitting time of $za^m$ on $C_a$. It follows that $|j-(n+p)|\le m$, and therefore $0<\delta<j$ for large $n$. In particular $w$ is on the path of an attachment of some label $\mu$ at $y_j$, strictly before its tree root when measured from $C_b$.

The incoming trees at $z,w,wh$ are well founded. An intertwiner cannot decrease height if both the vertex and its image have well-founded incoming trees. Indeed it sends each predecessor to a predecessor, so induction in the height formula gives the inequality. Thus

$$
\lambda+(n-r)=d(z)\ \le\ d(w)=\mu+(j-\delta)\
 \le\ d(wh)=\lambda+(n-r+m).
$$

Two distinct limit ordinals cannot be brought into this interval by adding finite ordinals. Hence $\mu=\lambda$. Every label of $a$ occurs in $b$, and reversing the argument gives equality of the label sets. This recovers $A$ and proves the theorem.
