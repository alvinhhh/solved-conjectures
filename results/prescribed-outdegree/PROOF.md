# Exact order versus a short cycle

[Alon's question](https://web.math.princeton.edu/~nalon/PDFS/split.pdf#page=4) · [Hao et al., §3.1](https://arxiv.org/pdf/2612.16770#page=6) · [Finite tests](verify.py)

Digraphs here are finite and loopless, with at most one arc per ordered pair. Opposite arcs are allowed. Given $1\le m\le N$ and $1\le s<N$, let $F(N,m,s)$ be the minimum, over $N$-vertex digraphs of minimum out-degree at least $s$, of the largest minimum out-degree induced by exactly $m$ vertices.

Write $G(N,s)$ for the **maximum directed girth** among the same digraphs. We prove
$$
 F(N,m,s)\ge1\quad\Longleftrightarrow\quad m\ge G(N,s).
 \tag{1}
$$
In particular, for every $N\ge3$,
$$
 F(N,m,2)=\left\lfloor 2m/N\right\rfloor .
 \tag{2}
$$
This determines the full input-degree-two slice of Alon's problem. It also shows that the proposed short-cycle bound $G(N,s)\le\lceil N/s\rceil$ of Caccetta and Häggkvist is equivalent, at each fixed $N,s$, to forcing an induced subgraph of minimum out-degree at least one on **every exact order** from $\lceil N/s\rceil$ to $N$. We do not prove the general short-cycle conjecture.

Call a set live if each vertex in it has an arc to another vertex of the set. A nonempty live set of size at most $k$ exists exactly when there is a directed cycle of length at most $k$. Indeed one can follow outgoing arcs in the set until the first repetition. A cycle itself is live. A nonempty set is closed if all its outgoing arcs stay inside it.

## 1. The short-cycle fact used below

We need the classical out-degree-two case of the Behzad–Chartrand–Wall and Caccetta–Häggkvist problem. Here is a proof for completeness.

**Lemma.** A digraph of order $t$ with minimum out-degree at least two has a nonempty live set of size at most $\lceil t/2\rceil$.

Suppose there is none. Write $k=\lceil t/2\rceil$. Say a nonempty set is narrow if its arcs have at most one distinct endpoint outside it. Every narrow set is live, so any two narrow sets intersect since they have more than $k$ vertices each.

Take a smallest narrow set $A$, which exists since the whole graph is narrow. Choose $v$ to be its unique external endpoint if one exists, and otherwise the endpoint of any arc from $A$. Thus some arc from $A$ goes to $v$ and all arcs from $A$ end in $A\cup\{v\}$.

Every nonempty $S$ with no arc to $v$ has at least two external endpoints. Otherwise it is narrow and $A\cap S$ is nonempty. This intersection is proper in $A$ since some vertex of $A$ points to $v$. Every arc from the intersection stays in $A$ and any such arc leaving the intersection leaves $S$. Hence the intersection is a smaller narrow set, impossible.

Start at $v$. The vertices reachable in at most $j<k$ steps send no arc to $v$, since such an arc would close a walk on at most $j+1\le k$ vertices, a live set. Therefore each of the first $k$ steps adds at least two vertices. This gives at least $1+2k>t$, a contradiction.

## 2. Interpolating to an exact order

**Extension lemma.** In any digraph of minimum out-degree at least two, if every nonempty closed set contains a nonempty live set of size at most $m$, there is a live set of size exactly $m$, provided $1\le m\le N$.

Induct on the number of vertices. Choose a smallest nonempty closed set $K$. In $K$ there is a nonempty live seed of size $a\le\min(m,\lceil |K|/2\rceil)$, by the hypothesis and §1, taking the smaller witness. Grow the seed one vertex at a time by adding a vertex pointing into the current set. This fills $K$, since otherwise the unadded part of $K$ would be nonempty and closed. Stop if size $m$ is reached. Continue growing in the whole graph until reaching $m$ or getting stuck.

In the latter case let $T$ be the grown set of size $t<m$. It contains a live subset of every size from $a$ to $t$, with $a\le\lceil t/2\rceil$. Its complement $U$ of size $u$ is nonempty and closed. If $u\ge m$, apply induction inside $U$, since closed sets there are closed in the whole graph.

Otherwise $t,u\le m-1$, so
$$
 \lceil t/2\rceil+\lceil u/2\rceil\le m\le t+u.
$$
Write $m=i+j$ with $\lceil t/2\rceil\le i\le t$ and $\lceil u/2\rceil\le j\le u$. Take the stored size $i$ in $T$. Every nonempty closed subset of $U$ contains a nonempty live set of size at most $j$ by §1. Induction inside $U$ gives size $j$. The disjoint union is live. This proves the extension lemma.

## 3. Extremal thresholds

A live $m$-set gives a cycle of length at most $m$, proving necessity in (1). Conversely assume every digraph in the class has such a short cycle. In any one of them take any nonempty closed set $W$. The digraph on $W$ still has minimum out-degree at least $s$. Retain it and replace the outgoing arcs of each outside vertex by arcs to all vertices of $W$. There are at least $s+1$ vertices in $W$. Every cycle in the resulting $N$-vertex graph is in $W$, so $W$ has the required short cycle. Apply the extension lemma if $s\ge2$. If $s=1$, a directed $N$-cycle already gives $G(N,1)=N$ and the whole graph is live.

Finally §1 and (1) give the lower bound in (2) for $\lceil N/2\rceil\le m<N$. At $m=N$ the minimum is two. For sharpness use the cyclic digraph with arcs to the next two positions, as in Hao et al., Corollary 3.1. A nonempty live set has no cyclic gap longer than two, so $2m\ge N$. If every selected vertex retains both arcs the set is the whole cycle. These give all upper bounds.

The distinction between a fixed graph and the universal quantifier matters. A disconnected graph can have a short cycle but no live set of a particular larger order. It is the closed-set condition, obtained by changing the graph in the universal problem, that permits interpolation.
