# When does the balanced spider uniquely maximize the number of connected zero forcing sets?

[Result and references](README.md) · 11 December 2026 · Unrefereed

## Statement and provenance

A blue vertex with exactly one white neighbor may turn it blue. A connected zero forcing set is an initially blue vertex set inducing a connected subgraph from which the entire graph can become blue. Write $Z_C^T(x)=\sum_S x^{|S|}$, summing over these sets in a tree $T$. Its coefficient sum $C(T)=Z_C^T(1)$ counts the sets.

Let $p\ge5$ be an integer. Among trees with $n$ vertices and $p$ leaves, the balanced spider $S_{n,p}$ has a single branch vertex and $p$ arms with lengths differing by at most one. A branch vertex has degree at least three. A multi-hub tree has at least two branch vertices. Define $n_{\rm sum}(p)$ as the least integer $N\ge p+2$ such that for every integer $n\ge N$ and every such multi-hub tree $T$, we have $C(S_{n,p})>C(T)$.

This is the definition immediately before Lemma 3.6 in Zipeng Wang, [*Resolution of Open Problems on Connected Zero Forcing Polynomials of Trees and Unicyclic Graphs*](https://github.com/MiroMeowCat-dev/connected-zero-forcing-polynomials/blob/v1.0.0/paper/main.tex#L163), [Zenodo v1.0.0](https://doi.org/10.5281/zenodo.24645996), issued 29 November 2026. The target is [Conjecture 6.1, the first conjecture following the table in §6](https://github.com/MiroMeowCat-dev/connected-zero-forcing-polynomials/blob/v1.0.0/paper/main.tex#L367-L369). Wang gives the tie construction in Proposition 3.7 and reports the exact threshold for $5\le p\le8$. The needed direction is a strict upper bound on every competitor for all later orders. We also determine all maximizers at the tie.

**Theorem.** Put $h=\lfloor(p-2)^2/4\rfloor$. Then
$$
                        n_{\rm sum}(p)=ph+3 .
$$
For $n\ge ph+3$ the balanced spider uniquely maximizes $C$ up to isomorphism among *all* trees of the given order and leaf count. At $n=ph+2$ there are exactly two maximizers up to isomorphism, the balanced spider and the tree on two adjacent branch vertices having respectively $\lfloor p/2\rfloor,\lceil p/2\rceil$ arms, all of length $h$.

The comparison concerns a single sum of coefficients. It gives no coefficientwise dominance assertion.

## 1. Count by groups of arms

The stem is the minimal subtree containing all branch vertices. Every component outside it is a path attached to one stem vertex, an arm of length $d\ge1$ measured in edges from its attachment. It contributes $d$ vertices outside the stem. Write $s$ for the stem order and group arms by attachment vertex, omitting empty groups. There are $p$ arms with total length $n-s$.

Every branch vertex belongs to any connected zero forcing set. Otherwise the set lies in just one component after deleting that vertex. At least two untouched components would require separate forces from the vertex, which cannot occur. Connectivity then includes the whole stem. On each arm the initial set takes a prefix, possibly empty. At most one prefix in each group can be empty, since two empty arms would prevent the first force into either. These conditions suffice. Finish all nonempty prefixes along their paths and then force into any empty arms from the stem. Each nonempty prefix has $d$ choices. Thus for a group $D$ of lengths (with multiplicities) put
$$
 F(D)=\left(\prod_{d\in D}d\right)\left(1+\sum_{d\in D}\frac1d\right),
 \qquad C(T)=\prod_{D} F(D).
$$
This is the value at $x=1$ of the factorization in Sanjay Mukherjee and Papi Ray, [Theorem 3.5, v3](https://arxiv.org/pdf/2611.10985v3). Wang §2 uses the earlier version. Repeated lengths refer to distinct arms. We count vertex subsets even when a symmetry interchanges them.

We use the reduction of [Wang, Lemma 3.6](https://github.com/MiroMeowCat-dev/connected-zero-forcing-polynomials/blob/v1.0.0/paper/main.tex#L163-L188). If $s\ge2$, both ends of a longest stem path are branch vertices by minimality, each with at least two arms. Thus there are $k\ge2$ nonempty groups, at least two of size at least two. Conversely, such groups can be placed along a path of $k$ vertices with two groups of size at least two at its ends. All path vertices then have degree at least three. If $s>k$, rebuild this way and add the freed $s-k$ vertices to an arm. This strictly increases the count since $F$ is strictly increasing in each length. We can therefore restrict attention to $s=k$ when finding a maximizer. A single group gives a spider.

## 2. A maximizer has globally balanced lengths

Wang’s Lemma 3.6 balances lengths within each group. [Mukherjee and Ray, Theorem 5.8](https://arxiv.org/pdf/2611.10985v3) give a stronger coefficientwise balancing result. Here is the calculation for totals.

Consider lengths $d,e$ with $e\ge d+2$. Transfer one vertex from the longer arm to the shorter one. If their group is the same, its factor after dividing out the product of the other lengths is $Rde+d+e$, where $R$ is one plus the sum of their other reciprocals. Its increase is $R(e-d-1)>0$.

For distinct groups, divide out both products of other lengths. The two factors together are $(ud+1)(ve+1)$, where $u,v\ge1$ are one plus the respective sums of the other reciprocals. Their increase is
$$
 uv(e-d-1)+u-v \ \ge\ v(u-1)+u>0.
$$
The transfer preserves order, leaf count and group sizes. Hence at any maximizer all lengths differ by at most one. With $s=k$, their minimum is $\lfloor(n-k)/p\rfloor$. This also proves that only the balanced spider can maximize among spiders.

## 3. The merger identity

For four leaves, [Mukherjee and Ray, Lemma 5.15](https://arxiv.org/pdf/2611.10985v3) use a shortest-arm extension to merge two groups of size two. We compute the change in the total for arbitrary group sizes.

Combine groups of sizes $a,b$ into one. Use the vertex saved from the stem to lengthen a chosen arm in the first group from $d$ to $d+1$. Let $A$ be the sum of reciprocals of the other $a-1$ lengths in that group, $B$ the sum of reciprocals of all $b$ lengths in the second, and $P$ the product of all lengths in the two groups except the chosen one. The change in the local count is exactly
$$
\begin{aligned}
 F_{\rm new}-F_{\rm first}F_{\rm second}
 &= P\big((d+1)(1+A+B)+1-(d(1+A)+1)(1+B)\big)\\
 &= P\big(1-A(dB-1)\big).
\end{aligned}
$$
All other factors are positive and unchanged. If $d$ is shortest in the two groups, then $dB\le b$ and $A\le(a-1)/d$. Since $A\ge0$ and $b-1\ge0$, we have $A(dB-1)\le A(b-1)\le(a-1)(b-1)/d$. Consequently
$$
 F_{\rm new}-F_{\rm first}F_{\rm second}
 \ \ge\ P\left(1-\frac{(a-1)(b-1)}{d}\right).
$$
When $a,b\ge2$ and $d=(a-1)(b-1)$, equality with zero requires every other length in both groups to equal $d$. Indeed equality requires both $A=(a-1)/d$ and $dB=b$, and these require every term to attain its upper bound.

A singleton group can always be merged into a larger one, choosing the singleton arm for the extension. The exact change is $P>0$ because $A=0$, regardless of its length. Two groups of size at least two remain available for path endpoints. Once all sizes are at least two, any pair can be merged and arranged along a shorter stem path, or as a spider when one group remains. Rebuilding avoids any adjacency restriction on the chosen pair.

## 4. Optimization at and above the last tie

Fix $n\ge ph+2$ and take a global maximizer. Sections 1–3 leave only $s=k$, globally balanced arms, and no singleton groups.

**At least three groups.** Here $p\ge6$ and $k\le p/2$. Any pair of sizes $a,b$ satisfies $a+b\le p-2$. For its shortest arm,
$$
 d\ge\left\lfloor\frac{ph+2-k}{p}\right\rfloor\ge h-1,\qquad
 (a-1)(b-1)\le\left\lfloor\frac{(p-4)^2}{4}\right\rfloor=h-(p-3)<h-1.
$$
A merger strictly improves the count, a contradiction.

**Two groups.** Here $a+b=p$. Choose a shortest arm over both groups and name its group first. Then
$$
 d=\left\lfloor\frac{n-2}{p}\right\rfloor\ge h\ge (a-1)(b-1).
$$
A merger improves the count strictly unless $d=h=(a-1)(b-1)$ and all lengths are $h$. This forces $n=ph+2$, and the product of the two integers $a-1,b-1$ with fixed sum $p-2$ is maximal only for the balanced split.

**One group.** Only the balanced spider remains. At $n=ph+2$ the exceptional two-group tree exists. Merging its groups gives exactly the balanced spider with arms $h+1,h,\ldots,h$, and the identity gives zero change. Thus the two candidates tie and are the only maximizers there. Above that order only the balanced spider remains. Since the tie violates strict dominance at $ph+2$, the least permanent threshold is exactly $ph+3$. $\square$

## Checks and scope

The proof is independent of finite checks. The accompanying [Python program](verify.py) checks the counting rule against the forcing process, the local algebra on tuples of small lengths, and the threshold by a separate integer dynamic program. The program uses only balancing within a group and removal of empty stem vertices for the optimization. It permits singleton groups, arbitrary allocations of total lengths across groups and every feasible number of groups. No threshold bound is used to prune competitors.

Every tree of order at least two results from adding a leaf to a smaller tree. Sorting the encodings of the rooted branches and taking the least encoding over all roots identifies isomorphism classes. Testing one legal force at a time suffices because another legal force can only color its target or leave it available. For the dynamic program, each additional group of $a$ arms of total length $m$ contributes $a$ leaves and $m+1$ vertices. The state also tracks the number of groups of size at least two, capped at two. Exactly the states reaching this cap admit a stem path with both endpoints eligible. Only the best product in each state is needed because every subsequent factor is positive.
