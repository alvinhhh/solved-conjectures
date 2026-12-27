# A sharp bound using the two cycle moments

This answers the coloring clause of [Yaqubi and Mirzavaziri, Question 8.5](https://arxiv.org/pdf/2612.39302v1#page=12). We keep exactly the two cycle moments in their [Theorem 5.2](https://arxiv.org/pdf/2612.39302v1#page=7). The [order algorithm](ALGORITHM.md) addresses the other clause.

## Statement

Let $G$ be finite, simple and undirected. A supported permutation $\sigma$ sends each vertex to itself or a neighbor. Give it probability proportional to $x^{\mathrm{cyc}(\sigma)} y^{\mathrm{fix}(\sigma)}$, where $x,y>0$ are fixed. Fixed points count as cycles. In an order $\prec$ an excedance is a vertex $v\prec\sigma(v)$. Put
$$
q=4\min_\prec\operatorname{Var}(\mathrm{exc}_\prec)-\operatorname{Var}(\mathrm{fix}),\qquad
B=\mathbb E\sum_C|C|^2,\quad O=\mathbb E\sum_C\mathbf1_{|C|\text{ odd}},\quad L=\mathbb E\sum_C|C|.
$$
The sums defining $B,O,L$ are over permutation cycles of length at least three. In particular $B\ge9O$.

**Theorem.** For every fixed choice of $x,y>0$,
$$
\begin{aligned}
\chi(G)\le3 &\quad\Longrightarrow\quad 18(q-O)\le B-9O,\\
\text{every }G &\quad\Longrightarrow\quad 12(q-O)\le B-9O .
\end{aligned}
$$
The [sharpness construction](SHARP.md) shows that the coefficients 18 and 12 are optimal. For the second line, 12 is optimal even on four-colorable graphs. The conclusions hold for the uniform law $x=y=1$.

Thus $18q>B+9O$ implies $\chi(G)\ge4$. The source criterion $q>0$ already gives $\chi(G)\ge3$ and $q=0$ characterizes bipartiteness. These statements together retain the original lower bound and can strictly improve it.

## The variance and the cycle orientations

Choose one traversal of each undirected simple cycle $C$ of length at least three, identifying rotations and reversals. Different cyclic edge sets on the same vertices are distinct. Let $d_C$ be the number of ascents minus descents on this traversal. Give $z_C(\sigma)$ the values $+1,-1,0$ according as $\sigma$ has this cycle in the chosen direction, in the reverse direction, or in neither. Then
$$
2\,\mathrm{exc}_\prec=n-\mathrm{fix}+\sum_C z_Cd_C .
$$
Indeed a transposition gives one excedance. Inverting only the factor for $C$ when present preserves the supported law and the fixed points, negates $z_C$ and fixes all other tags. This includes any overlapping alternative cycle, which stays absent when $C$ is present. So mixed terms between distinct tags and between tags and fixed points vanish in expectation. Each $z_C$ has mean zero. We obtain [Theorem 5.1](https://arxiv.org/pdf/2612.39302v1#page=6) in the form
$$
 Q_\prec=4\operatorname{Var}(\mathrm{exc}_\prec)-\operatorname{Var}(\mathrm{fix})
 =\sum_C w_Cd_C^2,\qquad w_C=\mathbb E z_C^2 .
$$
Here the sum uses the fixed list of graph cycles. Each $w_C$ includes both directions, so there is no extra factor of two. In particular $q\ge O$ by parity. A uniformly random order gives $\mathbb E_{\prec}d_C^2=|C|/3$. Comparison signs on nonadjacent arcs are independent, and consecutive cyclic comparisons have product of mean $-1/3$. Thus $q\le L/3$. For $m\ge3$,
$$
 12(m/3-\mathbf1_{m\text{ odd}})\le m^2-9\mathbf1_{m\text{ odd}},
$$
which proves the second line of the theorem.

## Random signs for a proper coloring

Choose a proper coloring, give its colors distinct positive priorities uniformly at random, and choose an independent fair sign $\epsilon_u$ for each vertex. Order by signed priority, breaking ties arbitrarily. On an arc $u\to v$, write $p_u,p_v$ for the two distinct unsigned priorities. The comparison is $\epsilon_v$ if $p_v>p_u$, and $-\epsilon_u$ otherwise.

In the cycle sum the sign at a vertex has coefficient $\pm1$ exactly when its priority lies strictly between its neighbors' priorities, and zero otherwise. Conditional on color priorities, the expected squared circulation equals the sum of the squared coefficients. Write $t_C$ for the number of vertices on $C$ whose two neighbors on $C$ have different colors. At each such vertex three distinct priorities appear and the middle event has probability $1/3$. Therefore
$$
 \mathbb E_{\prec}d_C^2=t_C/3.
$$
We use one random order for all cycles simultaneously.

With at most three colors, a four-cycle has a repeated color at opposite positions. Its other two vertices have same-colored neighbors, so $t_C\le2$. For $m=3,5$ and $m\ge6$, use $t_C\le m$. In every case $6t_C\le m^2+9\mathbf1_{m\text{ odd}}$. Averaging $Q_\prec$ and taking the minimum proves the first line.

## Strict improvement

For $k=3$ the original upper bound $q\le B/9$ always holds since $q\le L/3\le B/9$. Thus its inversion never excludes three colors. Our bound is at least as strong since $B\ge9O$. In $K_4$ every order agrees by symmetry. Writing $p_4>0$ for the probability of a four-cycle, we get $q-O=4p_4/3$ and $B-9O=16p_4$. The new test certifies four colors for every $x,y>0$. For example, under uniform weights $(24q,24O,24B)=(16,8,168)$.

For refinements with these same moments see [small graphs](FINITE.md). With the additional trace $L$ the [clique inequalities](CLIQUE.md) give arbitrarily high lower bounds. Using edge moments gives another [coloring test](ORDERS.md) that can exceed the clique number.

## Formal scope

[ScalarSigns](../../lean/ScalarSigns.lean) proves `ThreeColor.scalar_three_colorable` for arbitrary nonnegative weights on a finite family of injective graph cycles, with a proper map to three colors. It constructs actual vertex orders. It suffices to average over the three choices of middle color and fair signs on that color alone. Low and high colors have fixed positive signs. Their contributions sum to zero because an occurrence of the highest color contributes once with each sign of comparison and no lowest-color term survives. For each choice of middle color, the remaining coefficients are those above.

[ScalarVariance](../../lean/ScalarVariance.lean) proves `ThreeColor.Reversible.scalar_variance` for a finite law with the individual reversal symmetries and the excedance identity just used. It gives an order minimizing the variance and the coefficient 18 at that order. The construction of the concrete permutation law, tags and reversals is the written specialization above. The coefficient 12, optimality, refinements, algorithms, complexity and order classifications are written results.
