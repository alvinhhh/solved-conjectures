# Finite conjugacy class counts from primitive partitions

Let $T_n,P_n,I_n$ denote respectively the full transformation, partial transformation and symmetric inverse monoids on an $n$-element set, $n\ge1$. We count classes for $\sim_c$ in [Araújo, Konieczny and Malheiro, Problem 8.1, p. 39](https://arxiv.org/pdf/1301.1568v3#page=39). The classification is theirs. The finite formulas below extract the counts from that classification. The logarithmic growth for $T_n,P_n$ follows from the [exact-sum estimate](COUNT.md).

## Numbers of classes

Let $a_0=1$ and for $m\ge1$ let $a_m$ count primitive partitions of $m$ **including** the singleton. This is [A303362](https://oeis.org/A303362). For a finite formula use $a_m=1+G_m(1)$ in the [inclusion-exclusion sum](README.md). Write $p(m)$ for the ordinary partition function, with $p(0)=1$. Then
$$
\begin{aligned}
 \#(T_n/{\sim_c})&=\sum_{m=1}^n a_m,\\
 \#(P_n/{\sim_c})&=\sum_{m=0}^n \max(1,n-m)\,a_m,\\
 \#(I_n/{\sim_c})&=\sum_{m=0}^n p(m)p(n-m).
\end{aligned}
$$

For full maps the complete invariant is the set $A$ of divisibility-minimal cycle lengths by [Definition 5.2](https://arxiv.org/pdf/1301.1568v3#page=23) and [Corollary 6.3](https://arxiv.org/pdf/1301.1568v3#page=34). It is a nonempty primitive set. Realizing it needs at least $m=\sum_{j\in A}j$ vertices, and one cycle per member suffices. Map every remaining vertex to a fixed vertex on one of these cycles.

For partial maps the cycle set can be empty. By [Corollary 5.6](https://arxiv.org/pdf/1301.1568v3#page=26) we also record the maximum height $h$ among trees rooted at a vertex where the map is undefined, with zero if there is no such tree. In the finite case the recursive rank there is the longest path length in edges from a descendant to that root. A positive height $h$ requires $h+1$ further vertices and is realized by one path on that many vertices. All unused vertices may be isolated. Thus the possibilities are zero and $1\le h\le n-m-1$, giving $\max(1,n-m)$ choices. This includes the empty map when $A$ is empty and $h=0$.

The symmetric inverse formula is already in [Araújo, Kinyon and Konieczny, Theorem 2.16](https://arxiv.org/pdf/1810.03208#page=9) for $\sim_i$. On $I_n$ this counts the same classes, since both relations are equality of cycle-chain type, equivalently relabelling. See [Proposition 2.11](https://arxiv.org/pdf/1810.03208#page=7) and [*Four Notions of Conjugacy for Abstract Semigroups*, Corollary 2.15 and Remark 2.16](https://arxiv.org/pdf/1503.00915v2#page=9). Partition the $m$ cyclic vertices by cycle sizes and the other $n-m$ vertices by path sizes in **vertices**, counting each isolated point as a one-vertex path. The number of isolated points is forced if one uses the convention recording only nontrivial paths.

Each of the first two counts lies between $a_n$ and $n\sum_{j=0}^n a_j$. In particular
$$
 \log\#(T_n/{\sim_c})\sim\log\#(P_n/{\sim_c})\sim2\sqrt{K(1)n},
$$
where $K(1)$ is the constant in the exact-sum estimate.

## Sizes of individual classes

The same invariants also give sizes on the fixed labelled set. In the following formal power series take $n![z^n]$ of the indicated expression. Write $R=ze^R$ with $R(0)=0$, and $R_0=z$, $R_{h+1}=z\exp(R_h)$. These are the exponential series for rooted labelled trees, unrestricted and of height at most $h$, since the children of a root form an unordered set of rooted trees.

For a primitive cycle set $A$ define
$$
 C_A(z)=\exp\!\left(\sum_{\substack{j\ge1\\\exists d\in A:\ d\mid j}}\frac{R^j}{j}\right)
               \prod_{d\in A}\left(1-\exp(-R^d/d)\right).
$$
Here $C_\varnothing=1$. A cyclic component of cycle length $j$ is a cyclic ordering of $j$ rooted trees, with series $R^j/j$. Components form an unordered set. The allowed cycle lengths are exactly the multiples of members of $A$, and every $d\in A$ must occur. Replacing the exponential factor at $d$ by itself minus one imposes this last condition, giving the displayed product.

* For $T_n$, take $C_A$ for nonempty $A$.
* For $P_n$, take $C_A\exp(z)$ for $h=0$. For $h\ge1$ take $C_A(\exp(R_h)-\exp(R_{h-1}))$. The additional components form a set of terminal trees of the specified maximum height.
* For $I_n$, with $m_j$ cycles of size $j$ and $b_j$ paths of size $j$ including isolates, take
$$
                 \prod_{j\ge1}\frac{(z^j/j)^{m_j}}{m_j!}
                                     \frac{(z^j)^{b_j}}{b_j!}.
$$
  Indeed each directed path has a linear order on its vertices, while a directed cycle has a cyclic order. The factorials forget the ordering of components of the same kind and size.
