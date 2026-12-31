# Sharp collapsibility for claw-free graphs of even maximum degree

Let $G$ be a finite simple graph and let $I_n(G)$ consist of the vertex sets containing no independent $n$-set. An elementary $d$-collapse removes a face of size at most $d$ that lies in a unique maximal face, together with all its cofaces. The empty face is allowed. Write $C$ for the least such $d$ allowing reduction to the void complex.

**Theorem.** If $G$ is claw-free and $n\ge1$, then
$$
 C(I_n(G))\le \max_{A}\left(|A|+\left\lfloor\frac12\sum_{a\in A}\deg_G(a)\right\rfloor\right),
$$
where $A$ runs over all independent sets of cardinality at most $n-1$. In particular, at maximum degree at most $\Delta$,
$$
 C(I_n(G))\le (n-1)+\left\lfloor \frac{\Delta(n-1)}2\right\rfloor.
$$

For even $\Delta$ this is the sharp bound asked for in the paragraph immediately preceding [Kim and Lew, Problem 8.2](https://arxiv.org/pdf/1912.12605v1#page=32). Their Proposition 5.5 proves the corresponding bound for links of independent $(n-1)$-sets, and their Theorem 1.9 bounds the rainbow number. The extra issue here is that links change when earlier stars are removed. We order the removals so that the single-neighbor part of each new link is still flag after the double neighbors are decided.

## Removing stars in order

Fix a total order on the vertices. For equal-sized sets the one containing the first vertex in the symmetric difference comes first. Process all independent sets $A$ of size less than $n$ in decreasing order of size, breaking ties by this rule. This includes the empty set at the end. At each step remove all remaining faces containing $A$.

Just before processing $A$, the remaining complex consists precisely of the faces of $I_n(G)$ containing no earlier set. In particular $A$ is still a face. For $X\subseteq V(G)\setminus A$ its link membership means that $A\cup X$ has no independent set larger than $A$, and no independent set of the same size earlier than $A$. This statement also applies when $|A|=n-1$, since larger sets are excluded by the original complex. Denote this link by $K_A$.

If $K_A$ has a $d$-collapse sequence to the void complex, adjoining $A$ to each collapsing face gives a sequence of $(d+|A|)$-collapses of the current complex removing exactly the faces containing $A$. Indeed all cofaces of such a lifted face contain $A$ and correspond bijectively to the cofaces in the current link. In particular uniqueness of the maximal coface is preserved. This proves the description of the successive complexes by induction, once the link bounds below are established.

## A small obstruction in each link

Let $N_A(Y)$ denote the vertices of $A$ adjacent to some member of $Y$, for $Y$ disjoint from $A$. Every vertex outside $A$ has at most two neighbors in $A$, since three would induce a claw. An outside vertex with no such neighbor cannot belong to the link. Let $U$ and $B$ be the outside vertices with respectively one and two neighbors in $A$.

Suppose $X\subseteq U\cup B$ is outside $K_A$. Comparing $A$ to an independent set witnessing failure, there is a nonempty independent $Y\subseteq X$ with either
$$
 |N_A(Y)|<|Y|,\qquad\text{or}\qquad
 |N_A(Y)|=|Y|\ \text{ and }\ \min Y<\min N_A(Y). \tag{1}
$$
Indeed take the part outside $A$ of the witness. Its neighbors in $A$ form a subset of the removed part. Conversely $(A\setminus N_A(Y))\cup Y$ gives a witnessing independent set whenever (1) holds.

Choose $Y$ inclusion-minimal with (1). We claim $|Y\cap U|\le2$. In the strict case, deleting any $y\in Y$ gives at least $|Y|-1$ neighbors by minimality. Thus $|N_A(Y)|=|Y|-1$ and no vertex of this neighborhood has just one neighbor in $Y$. Counting incidences gives
$$
 2|Y|-|Y\cap U|\ge 2(|Y|-1).
$$

In the equality case put $y_0=\min Y$. Deleting any $y\ne y_0$ loses no neighbor. Otherwise the smaller set either has a strict surplus or has equal size and still wins by $y_0$, contradicting minimality. Deleting $y_0$ loses at most one neighbor, since losing two would give a strict surplus. Therefore at most one vertex of $N_A(Y)$ has just one neighbor in $Y$, and
$$
 2|Y|-|Y\cap U|\ge 2|Y|-1.
$$
The empty set cannot have a strict surplus. These arguments include the singleton case.

## Completing the collapse

Decide each member of $B$ by deletion or link. At the end, with accepted set $D\subseteq B$ a face of $K_A$, the complex on the remaining ground set $U$ consists of the $Z\subseteq U$ with $D\cup Z\in K_A$. Every nonface $Z$ contains a nonface of size at most two. Indeed apply the preceding argument to $D\cup Z$ and take $Y\cap U$. The witness $Y$ remains available using just $D$ and those vertices. Thus after ignoring absent vertices the complex is flag.

For clarity, deletion costs zero and linking costs one. Lift the link collapse by adjoining the branching vertex and then collapse the deletion. A flag complex on at most $u$ vertices collapses with cost at most $\lfloor u/2\rfloor$. If it is not a simplex, choose a missing pair and branch on the first vertex. Its deletion has at most $u-1$ vertices and its link has at most $u-2$, both still flag. Induction proves the claim with the simplex removed at cost zero. These are also the bounds of [Kim and Lew, Lemma 3.1 and Proposition 3.5](https://arxiv.org/pdf/1912.12605v1#page=7).

Thus
$$
 C(K_A)\le |B|+\lfloor |U|/2\rfloor
 =\left\lfloor\frac12\sum_{a\in A}\deg_G(a)\right\rfloor.
$$
Lifting each link collapse proves the theorem.

## Sharpness and scope

For $\Delta=2s$, $n\ge2$ and $s\ge1$ take the $s$th power of the cycle of length $(s+1)n$, as in [Kim and Lew, Proposition 7.1](https://arxiv.org/pdf/1912.12605v1#page=27). Each neighborhood is covered by two cliques, so this graph is claw-free. Its independent $n$-sets are exactly the $s+1$ residue classes modulo $s+1$, by summing the cyclic gaps. A maximal face omits one point of each class, and any face omitting two points of one class extends to at least two maximal faces. Thus no first collapse can cost less than $(s+1)(n-1)$. For $\Delta=0$ the edgeless graph on $n$ vertices gives the same assertion, and for $n=1$ the cost is zero.

For odd $\Delta$ the displayed upper bound can exceed $(\Delta+1)(n-1)/2$. That smaller expression fails already at $\Delta=3$, as the [degree-three construction](ODD.md) shows.
