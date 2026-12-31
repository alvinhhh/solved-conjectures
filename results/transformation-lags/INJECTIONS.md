# Partial injections on sets of any cardinality

Let $I(X)$ be the monoid of partial injections of a set $X$. We work in ZFC, apply maps on the right and use the entire ambient set, including unused points. A component of a partial injection $a$ is one of the following, with the indicated cardinal multiplicity.

| Component | Count |
|---|---|
| cycle of length $j\ge1$ | $C_j(a)$ |
| double ray (arrows along $\mathbb Z$) | $D(a)$ |
| right ray (initial point, no terminal point) | $R(a)$ |
| left ray (terminal point, no initial point) | $L(a)$ |
| finite path of $r\ge1$ vertices | $F_r(a)$ |

A path here has $r-1$ edges. In particular an unused point contributes to $F_1$. The decomposition follows by continuing in both directions wherever possible, using uniqueness of successors and predecessors.

[Problem 6.1 of *Four Notions of Conjugacy for Abstract Semigroups*](https://arxiv.org/pdf/1503.00915v2#page=31) asks for $\sim_c$ and one-step $\sim_p$ on uncountable $X$. The second theorem also treats the inverse-monoid part of [Problem 8.6 of *Conjugation in Semigroups*](https://arxiv.org/pdf/1301.1568v3#page=40).

## 1. The cardinal tails for c-conjugacy

**Theorem.** We have $a\sim_c b$ exactly when the following cardinals agree for $a$ and $b$:
$$
 C_j\ (j\ge1),\qquad D,\qquad D+R,\qquad L,\qquad
                  L+\sum_{r\ge n}F_r\quad(n\ge2).
$$
No unused points are counted here.

[Proposition 2.8 and Theorem 2.14 of *Four Notions*](https://arxiv.org/pdf/1503.00915v2#page=7) give the graph criterion on any set and the countable classification, respectively. We recall the graph test to explain precisely why the tail theorem follows.

For $a\ne0$ an admissible witness $g$ for the equation $ag=gb$ must keep every nonzero left multiple of $a$ nonzero upon right multiplication. This is equivalent to $Xa\subseteq\operatorname{dom}g$, where $Xa$ is the set of defined values. Indeed, each such value is the sole value of some singleton left multiple, and all values of all left multiples lie in $Xa$. The equation now forces $g$ to be defined on the entire support $\operatorname{dom}a\cup Xa$, to send each arrow to an arrow and to send terminal points to terminal points. Conversely any injection on this support with these properties is a witness when left undefined elsewhere. For $a=0$ the empty injection gives the directed witness. The two directions are independent and both are required.

Thus cycles go to cycles of equal size, double rays to double rays, right rays to right rays or double rays, left rays to left rays, and finite paths of size $r\ge2$ to terminal segments of finite paths of size at least $r$ or of left rays. Different source components use different target components. Indeed, two forward-infinite segments in a single ray or double ray meet, and terminal segments in a single component meet. The cases of cycles are immediate. These observations give the required inequalities in the forward direction, and the other direction yields equality.

For sufficiency we describe the forward assignment under the corresponding inequalities. Match cycles separately. For double and right rays first allocate the double rays into the target double rays. If the target double stock is finite, the sum inequality leaves enough right and remaining double rays. If infinite, reserve two disjoint stocks of its full cardinality, one for doubles and one available along with the right rays for rights.

Here are details for the terminal components, including singular cardinals. First assign left rays to left rays. When the target has infinitely many left rays, split them into two stocks of the original cardinality and use only the first for this assignment. If the target has finitely many, use exactly the required number. For each $n\ge2$ the remaining target stock consisting of left rays and finite paths of size at least $n$ dominates the source count of finite paths of size at least $n$. This follows by ordinary cancellation for finite totals and by the stock reservation or deletion of only finitely many items for infinite totals.

Denote these remaining target tail cardinalities by $H_n$. They are nonincreasing, and therefore eventually constant, say $H_n=\mu$ for $n\ge n_0$. If $\mu$ is finite, the target tail from $n_0$ consists of exactly $\mu$ unused left rays. Indeed any finite path in this finite tail would cause a strict decrease when its size is passed. Assign all source paths of size at least $n_0$ to these rays, which suffice by the tail inequality. For infinite $\mu$, the tail from $n_0$ contains disjoint stocks, one of size $\mu$ for each $n\ge n_0$, eligible for size $n$. To see this, treat the reserved left rays as a further bin at infinity. Split each infinite bin of a given length into countably many copies in cardinality, one for each requested level. If infinite bins in the tail at $n$ supply $\mu$, their $n$th pieces suffice. Otherwise $\mu=\aleph_0$ and nonempty finite bins occur at arbitrarily large lengths. Partition these nonempty finite bins beyond $n_0$ into countably many unbounded subfamilies and use one per requested level, discarding its ineligible initial bins. This proves the stock assertion.

When $\mu$ is infinite, use these stocks to assign all finite source paths of size at least $n_0$. To handle the shorter levels, reserve beforehand a separate part of the constant tail of size $\mu$ for each shorter level if $\mu$ is infinite. This can be done by the same splitting, or by splitting the stock for $n_0$ before using it. Now descend from $n_0-1$ to 2. Whenever a newly included target bin is infinite, split it into full-size stocks for the current and each lower level. As long as the available total is finite, ordinary subtraction of the already matched larger paths proves sufficiency. Once it is infinite, at every subsequent level the reserved stocks have the full cardinality of the eligible tail, since the number of shorter levels is finite. This constructs the injection. Carry out the reversed construction independently and map each component into its assigned segment.

## 2. Exact lag and the primary distance

Fix $m\ge1$. Let $a\sim_{p}^{[m]} b$ mean that $m$ successive primary steps suffice, allowing repetitions. A single primary step means $a=uv$, $b=vu$ for partial injections $u,v$. A lag-$m$ pair is a pair of partial injections $g,h$ with $ag=gb$, $bh=ha$, $gh=a^m$, $hg=b^m$.

**Theorem.** The following four tests are equivalent.

1. $a\sim_p^{[m]} b$.
2. There is a lag-$m$ pair.
3. All the $C_j,D,L,R$ agree separately. There is a partial matching between the finite paths on the two sides. Matched sizes differ by at most $m$, and the matching covers every path of size greater than $m$ on both sides.
4. All the $C_j,D,L,R$ agree separately. For every pair of integers $m<l\le u$, the following inequality and its reverse hold:
$$
          \sum_{s=l}^u F_s(a)
              \ \le\ \sum_{s=l-m}^{u+m}F_s(b).
$$

Here the reverse means interchange $a,b$ and retain the same intervals. In particular taking $m=1$ answers the single-step question. Allowing any finite $m$ gives $\sim_p^*=\sim_w$. The minimal positive lag is the least positive number of steps. Equality of elements can separately be given distance zero.

For countable sets the matching descriptions of the single step and the transitive closure are already in [Kudryavtseva and Mazorchuk, §5, Lemma 14 and Theorem 15](https://publi.math.unideb.hu/paper/1148/download/10_5486_PMD_2007_3354.pdf#page=10). Their size convention includes singletons. For finite sets see also [Jack, §8, especially Lemma 8.1](https://arxiv.org/pdf/2411.16284v1#page=11) for bounded compositions. His index $j$ counts recursive doublings from one step, so it corresponds to $2^{j-1}$ steps. Here $m$ counts the steps themselves. Here we give the exact lag statement, including its interval inequalities for arbitrary cardinals.

**From steps to lag.** The composition argument at the start of [the interpolation proof](LAG.md) works in every monoid.

**From lag to the interval inequalities.** The domain of $g$ contains the domain of $a^m$. Along a path, once $g$ becomes undefined it stays undefined, by $ag=gb$. On its defined part it follows arrows, and the last defined image must be terminal if there is a last defined point on the path.

Cycles and double rays therefore embed as entire components of the same kind and size. A right ray maps into a right ray or a double ray. Its first point $x$ has $(xg)h=xa^m$. If $xg$ had more than $m$ predecessors in succession, $bh=ha$ would give more than $m$ successive predecessors of $xa^m$, impossible. Thus the image lies on a right ray. On a left ray, $g$ is defined at least up to the point $m$ steps before its terminal, and the defined images form a left-infinite path ending at a terminal. Distinct components of each kind occupy distinct targets. Applying this argument to $h$ yields the four families of equalities by Cantor–Bernstein.

Consider a path on $s>m$ vertices, with first vertex $x$. A prefix of at least $s-m$ vertices maps under $g$ to a terminal segment. The same predecessor argument for $xg$ bounds the number of unused preceding vertices by $m$. Thus the target is finite, with size between $s-m$ and $s+m$. Distinct such paths use distinct target terminals. Counting gives every interval inequality, and $h$ proves the reverse ones.

**From the inequalities to matching.** First seek an injection of the paths of size $>m$ on the first side into allowed paths on the second side. Split each infinite target bin into full-size parts, one for each of its finitely many neighboring source sizes. For a source size with an infinite neighbor, take one of largest cardinality. The singleton interval inequality shows it can take the whole bin of that source size, using only the part marked for it.

Each remaining source path has finitely many possible partners. For any finite selection of them form the union of the integer intervals $[s-m,s+m]$ for their sizes $s$. Each contiguous run of this union is $[l-m,u+m]$ for the least and greatest contributing source sizes of that run. Its available count dominates the selected number in that run by the inequality for $[l,u]$. No earlier assignment has used these finite target bins. This is Hall's condition for every finite family. Each individual choice set is finite, so compactness gives the injection. Explicitly, take the product of the finite discrete choice sets and impose the closed conditions that each two choices differ. Every finite subsystem is satisfiable by finite Hall.

Construct the opposite injection in the same way. In their directed union every vertex has at most one incoming and one outgoing edge and every required vertex has an outgoing edge. A component is a directed path, a ray, a double ray, a cycle (possibly two opposite arcs) or an isolated vertex. On finite directed paths choose alternating edges from the start, leaving at most the sink uncovered. On rays choose alternating edges from the finite end. Double rays and cycles have alternating perfect matchings because the graph is bipartite. Isolated vertices are optional. This proves the matching test.

**From matching to steps.** For a single step interleave each matched pair along an alternating path in two colours, one colour for each copy of $X$. This works for equal sizes and for sizes differing by one. A singleton may stand alone. Interleave paired cycles and rays in the same way, preserving the ray direction and whether it has an initial or a terminal point. Let $u$ consist of all arrows from the first colour to the second, $v$ of the reverse-colour arrows. They are partial injections and two successive arrows on either colour give exactly the required transformation.

For $m>1$ use length zero for the absent partner of an unmatched finite path. Move each paired length to the other in $m$ increments of absolute value at most one, omitting length zero at each stage. Keep cycles and rays fixed in type. If $X$ is infinite the intermediate sets have size at most $|X|$. Adjoin enough unused points at each intermediate stage to reach $|X|$ and use independent identifications with $X$. Such singletons need no partners at a single step.

For finite $X$ the total of the finite lengths is the same at both ends. Give a decreasing pair one outgoing token per unit of decrease and an increasing pair one incoming token per unit of increase. Match all outgoing to incoming tokens. The resulting bipartite multigraph has maximum degree at most $m$ and its edges split into $m$ matchings. Indeed add dummy vertices to equalize side sizes and then join available deficits to reach degree $m$ everywhere. Regularity gives a perfect matching by Hall, and deletion and induction finish the proof. Use one matching per stage to transfer units. Each length changes by at most one and the total stays fixed. This constructs the required sequence of single steps on the prescribed set.

## 3. Counts

If $|X|=\kappa$ is infinite, put $\lambda=|\{\nu:\nu\text{ is a cardinal and }\nu\le\kappa\}|$, including finite cardinals. Each of $\sim_c,\sim_p^*,\sim_w$ on $I(X)$ has exactly $\lambda^{\aleph_0}$ classes. Indeed the countably many component multiplicities already determine an isomorphism type, giving the upper bound. Every sequence of permitted cycle counts is realized by disjoint cycles with unused points added as needed. These sequences give the lower bound for each relation.
