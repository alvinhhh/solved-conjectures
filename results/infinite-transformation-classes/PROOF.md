# Mutual homomorphisms of functional graphs

This chapter counts Otto classes. The [shift construction](SHIFT.md) and the [implications between the equivalences](README.md#proof-of-the-table) give the other counts in Problem 7.9. The [counting correction](CORRECTION.md) treats the earlier argument and partial maps.

Work in ZFC. Write $\kappa=|X|\ge\aleph_0$, $\mathfrak c=2^{\aleph_0}$, $\mu=\min(\kappa,\mathfrak c)$ and $\theta=\kappa^+$. Identify cardinals with their initial ordinals. A map has an edge from $x$ to its image, and connectivity is undirected. A homomorphism from $a$ to $b$ is a total map $g$ satisfying $ag=gb$ in right action notation. Two maps are Otto conjugate if there is a homomorphism each way. This is also $\sim_c$ on the full transformation monoid, which has no zero.

**Theorem.** Among maps on $X$ with no cycle and no double ray, the number of Otto classes is $\theta^\mu$, and exactly $\theta^{\aleph_0}$ of these have a connected representative. Both counts are unchanged if the restriction on cycles and double rays is removed.

The component criterion below is the right-ray criterion of [Araújo, Konieczny and Malheiro, Theorem 6.1](https://arxiv.org/pdf/1301.1568v3#page=33). We give the argument to specify exactly which order is being counted.

## Components and the order on sequences

In a component with neither a cycle nor a double ray the relation of immediate predecessor is well founded. Otherwise an infinite backward history could be continued forwards to form a double ray. Give each vertex its ordinal height

$$
d(v)=\sup_{u\mapsto v}(d(u)+1).
$$

All heights are below $\theta$ by well-founded induction and regularity of $\theta$. The heights increase strictly along any forward orbit. Use the set $P$ of all strictly increasing sequences of length $\omega$ in $\theta$, with preorder

$$
s\preceq t\quad\Longleftrightarrow\quad
\exists m<\omega\ \forall i<\omega\quad s_i\le t_{i+m}.
$$

Pick one forward orbit in each component and record its heights. Any two forward orbits in the same component meet because eventual meeting, allowing different numbers of steps, is an equivalence containing every edge. Thus the choice changes the sequence only up to mutual domination.

A source component maps to a target component exactly when the source sequence is dominated by the target sequence. A homomorphism cannot decrease heights, by induction. The image of the chosen orbit meets the target orbit, so the inequalities hold on a tail up to an integer shift. Increasing the shift makes it nonnegative and covers the finite initial segment by monotonicity. Conversely, for a witnessing shift $m$, send the $i$th orbit point to target point $i+m$. Extend to the other points in increasing order of first hitting time of the chosen orbit. If a parent has been sent to a point of at least its height, each child can be sent to a predecessor of at least the child's height by the supremum formula. Children need not have different images.

Every $s\in P$ occurs. Use a ray $x_i\mapsto x_{i+1}$ and put the tree of finite strictly decreasing sequences below $s_i$ at $x_i$, identifying its empty sequence with $x_i$ and deleting the last entry along every tree edge. The tree alone gives height $s_i$. At $i>0$ the additional predecessor $x_{i-1}$ does not increase this value, since $s_{i-1}+1\le s_i$. These components have at most $\kappa$ points, even for singular $\kappa$. To give any one of them size exactly $\kappa$ add $\kappa$ leaves at $x_1$, which already has height at least one. No cycle or double ray is introduced.

Since different source components can use the same target component, the invariant of a disjoint union with sequence set $A$ is exactly

$$
\downarrow A=\{s\in P:\exists t\in A,\ s\preceq t\}.
$$

All nonempty $A$ of size at most $\kappa$ occur by taking the indicated disjoint unions, using padding as above. Connected representatives correspond to principal downsets.

## Upper bounds

There are at most $\theta^{\aleph_0}$ principal downsets. Counting lists of generators gives the bound $\theta^\kappa$ for all such downsets. A second bound $\theta^{\mathfrak c}$ follows from the next observation.

**Small coinitial families.** Every subset $U$ of $P$ has a subset $B$ of size at most $\mathfrak c$ such that for each $y\in U$ some $z\in B$ satisfies $z_i\le y_i$ for all $i$.

For nonempty $U$ start with one member. Over $\omega_1$ stages, at each successor stage retain all previous members and adjoin a witness in $U$ for every realizable system

$$
z_i<b^i_i\quad(i\in I),\qquad I\subseteq\omega,
$$

where each $b^i$ is a previously chosen member. Take unions at limits. There are at most $\mathfrak c$ choices at each stage since $\mathfrak c^{\aleph_0}=\mathfrak c$. The union $B$ has the same size bound, and every countable list of its members occurs together at some stage. Fix $y\in U$. In each coordinate where some member of $B$ is strictly above $y_i$, choose $b^i$ with the least such value. Use all these coordinates for $I$. The system has witness $y$ in $U$, so it has a witness $z$ in $B$. Minimality gives $z_i\le y_i$ on $I$, and the same inequality holds off $I$ by definition. For empty $U$ take $B$ empty.

Apply this observation to the complement of a downset. The complement is upward closed for pointwise order, so it is the pointwise upward closure of $B$. Hence there are at most $(\theta^{\aleph_0})^{\mathfrak c}=\theta^{\mathfrak c}$ possibilities. Taking the smaller bound gives $\theta^\mu$.

## Lower bounds

The sequences $s_i=\omega\cdot\xi+i$ for $\xi<\theta$ give $\theta$ different principal downsets. Here and in the constructions below all operations on entries are ordinal operations. For either $\nu=\aleph_0$ or $\nu=\mu$ we have

$$
\theta^\nu=\max(\theta,\kappa^\nu).
$$

Indeed the range of any such function into $\theta$ is bounded since $\nu<\operatorname{cf}(\theta)=\theta$, and each bound has cardinality at most $\kappa$.

Use successive blocks of lengths $n+1$, beginning at $T_n=n(n+1)/2$ for $n=0,1,\ldots$. For the connected count take any function $f:\omega\to\kappa$ and fix a sequence $e(n)$ of nonnegative integers in which each nonnegative integer occurs infinitely often. Put

$$
s(f)_{T_n+j}=\omega\cdot(\kappa\cdot n+f(e(n)))+j,\qquad 0\le j\le n .
$$

These sequences are strictly increasing and all entries are below $\theta$. Comparing at the start of a block of length greater than the shift shows that $s(f)\preceq s(g)$ requires $f(i)\le g(i)$ for each $i$. Indeed an offending coordinate is repeated in arbitrarily late blocks, and the multiplication by $\omega$ separates different values even after any finite addition. Mutual domination requires equality. This gives $\kappa^{\aleph_0}$ principal downsets.

For the total count, fix a family $R$ of $\mu$ different infinite binary strings. Enumerate all finite binary strings without repetition and let $b_x(n)$ record whether the $n$th string is a prefix of $x\in R$. For distinct $x,y$, both patterns $(1,0)$ and $(0,1)$ occur infinitely often. Use

$$
t(x,\alpha)_{T_n+j}=
 \omega\cdot\big(\kappa\cdot(2n+b_x(n))+\alpha\big)+j,
 \qquad 0\le j\le n,\quad\alpha<\kappa .
$$

Again these are in $P$. The block-start comparison gives

$$
t(x,\alpha)\preceq t(y,\beta)
\quad\Longleftrightarrow\quad x=y\ \text{and}\ \alpha\le\beta.
$$

For different strings choose an arbitrarily late block with pattern $(1,0)$. For equal strings compare the labels, using shift zero for sufficiency. For each $f:R\to\kappa$ use the set of $\mu$ generators $t(x,f(x))$. The equivalence just proved recovers $f$ from the downset. This gives $\kappa^\mu$ choices and finishes both bounds.

## Adding the remaining components

If there is a cycle, the set of cycle lengths determines a map up to at most one Otto class for each such set. Indeed each cycle can map to a matching cycle, and the trees feeding it can follow predecessors around that cycle. A component without cycles can map to a cycle as well. Choose one forward orbit, map it around the cycle and extend from all points by their hitting times. Thus there are at most $\mathfrak c$ extra classes. In the absence of cycles, if a double ray exists then all components can map into that double ray by the same argument, giving one further class. Existence of a cycle is preserved by homomorphism, and in the acyclic case so is existence of a double ray. The first family of classes therefore remains intact. Since $\theta^{\aleph_0}\ge\mathfrak c$, neither total is changed.
