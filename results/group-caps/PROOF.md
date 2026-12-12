# An exact domain test for spending caps

[Question and sources](README.md) · [Lean proof](../../lean/GroupCaps.lean) · [Exact checks](verify.py)

## The domain test

Fix finite sets of projects $J$ and participants $I$, with $|I|\ge2$. Fix $T>0$. A nonnegative bundle $x$ has cost $|x|=\sum_j x_j$. Let $D\subseteq\mathbb R_+^J$ be closed and convex, contain zero and contain some positive point on each coordinate axis. Assume $D$ is downward closed, meaning $0\le y\le x\in D$ implies $y\in D$. It may be unbounded. Write $e_j$ for the $j$th coordinate vector and put

$$
A=\{x\ge0:x_j e_j\in D\text{ for all }j\}.
$$

Each participant has a positive budget $B_i$, with $\sum_i B_i=T$, and utility $v_i\cdot x$. Valuations are nonnegative, with a positive entry in every project column. A common allocation must lie in $D$ and cost at most $T$.

Keep the producer and budget rules of [Kroer and Peters, Definition 1](https://arxiv.org/pdf/2503.16414v3#page=7). Personalized prices are nonnegative and satisfy

$$
\sum_i p_{ij}\le1,\qquad x_j>0\ \Longrightarrow\ \sum_i p_{ij}=1.
$$

A Lindahl equilibrium requires $p_i\cdot x\le B_i$ for each $i$ and

$$
y\in D,\quad p_i\cdot y\le B_i
\quad\Longrightarrow\quad
v_i\cdot y\le v_i\cdot x.
$$

In particular, a comparison $y$ may cost more than $T$ at unit prices. The [weak core](https://arxiv.org/pdf/2503.16414v3#page=10) consists of allocations for which no nonempty coalition $S$ has a bundle $y\in D$ of cost at most $\sum_{i\in S}B_i$ strictly improving every member’s utility.

**Theorem.** The following are equivalent.

1. Every bundle in $A$ of cost at most $T$ belongs to $D$.
2. For every positive split of $T$ and every supported nonnegative valuation matrix there is a Lindahl equilibrium.
3. For every positive split of $T$ and every entrywise positive valuation matrix the weak core is nonempty.

If condition 1 fails, there is a single choice of budgets and strictly positive valuations for which every allocation is blocked by a singleton. The identity of the blocking participant can depend on the allocation.

### From the domain test to equilibrium

Each axis section of $D$ is a closed interval from zero to a positive endpoint, or the whole nonnegative axis. Hence $A$ is a box, with missing caps permitted. Downward closure gives $D\subseteq A$.

Use the [box existence and convergence theorem](https://github.com/alvinhhh/solved-conjectures/blob/1023f6a6fbbeec61341c81da7930daf37f1f25cf/results/capped-dynamics/PROOF.md) on $A$. It applies even with zero valuation rows and when total cap capacity is below the budget. Its allocation $x$ has cost at most $T$ and so belongs to $D$ by condition 1. Every comparison available in $D$ was available at the same prices in $A$. All the Lindahl inequalities therefore hold on $D$.

This is why the box in the existence proof uses the **whole** axis sections. The finite test below can truncate at $T$ because it checks only the common allocation.

### From equilibrium to the weak core

If $S$ could block using $y$, each member would have to pay more than their budget for $y$ at the equilibrium prices. Otherwise demand optimality would preclude strict improvement. Yet

$$
\sum_{i\in S}B_i
<\sum_j y_j\sum_{i\in S}p_{ij}
\le\sum_j y_j
\le\sum_{i\in S} B_i .
$$

Thus condition 2 implies condition 3, even if we allow all the valuations in condition 2.

### A failed test produces two conflicting demands

Suppose $b\in A$ has $|b|\le T$ but $b\notin D$. Add its single-coordinate terms $b_j e_j$ one at a time. Just before the first failure, the partial sum $y$ is in $D$, and the next term $z$ is in $D$ because $b\in A$. They have disjoint supports,

$$
y+z\notin D,\qquad |y|+|z|\le T .
$$

Strictly separate $y+z$ from the closed convex set $D$. There are $a\ge0$ and $K$ such that

$$
a\cdot x\le K\quad(x\in D),\qquad L:=a\cdot(y+z)>K.
$$

Indeed, start with any separating linear functional. Replacing its negative coefficients by zero preserves its upper bound on $D$, since one can zero out the corresponding coordinates of any $x\in D$. It can only increase its value at $y+z$. Also $K\ge0$ since $0\in D$.

Choose

$$
\delta=\frac{L-K}{L+2T+1}.
$$

Then $0<\delta<1$ and $K+2\delta T<(1-\delta)L$. Pick two distinct participants, numbered 1 and 2. Assign them initial budgets $(1-\delta)|y|$ and $(1-\delta)|z|$. Distribute the remaining money equally among **all** participants. The remainder is at least $\delta T>0$, so this gives a positive split for any fixed population size.

Put $w_j=a_j$ when $y_j>0$ and $w_j=0$ otherwise. Give participant 1 the vector $w+\delta\mathbf1$ and every other participant the vector $a-w+\delta\mathbf1$. All valuations are strictly positive. The two participants can separately buy $(1-\delta)y$ and $(1-\delta)z$ at unit cost. Both bundles lie in $D$ by downward closure.

If neither can strictly improve on an allocation $x$ this way, disjointness gives

$$
(1-\delta)L
\le v_1\cdot x+v_2\cdot x
=a\cdot x+2\delta|x|
\le K+2\delta T,
$$

a contradiction. Thus condition 3 fails. This also rules out equilibrium directly since every personalized unit price is at most one. $\square$

## Specialization to overlapping groups

Let the admissible set be given by finitely many constraints

$$
x\ge0,\qquad \sum_{j\in S_r}x_j\le C_r\quad(r\in R),\qquad C_r>0.
$$

This set is closed, convex and downward closed. A sufficiently small positive amount on any single project is feasible, including when the family is empty. Put

$$
c_j=\min\big(\{T\}\cup\{C_r:j\in S_r\}\big).
$$

On bundles costing at most $T$, membership in $A$ means $0\le x_j\le c_j$ for every $j$. For a fixed group $S_r$, the largest possible sum over that group in the truncated box is

$$
\min\left(T,\sum_{j\in S_r}c_j\right).
$$

The two upper bounds are immediate. For attainment put $W=\sum_{j\in S_r}c_j$. If $W>0$, spend $c_j\min(T,W)/W$ within the group and zero outside. If $W=0$, use the zero vector. Consequently condition 1 is equivalent to

$$
\min\left(T,\sum_{j\in S_r}c_j\right)\le C_r\qquad\text{for all }r .
$$

In particular the test uses the tightest axis bounds from **all** groups, even when testing just one row.

## Examples and independent checks

Take $T=2$, budgets $(1,1)$ and constraints $x_1+x_2\le1$, $x_2+x_3\le1$. The vector $(1,0,1)$ spends the full budget. All three $c_j$ equal one, so the first group fails the test. With $v_1=(8,2,2)$ and $v_2=(2,8,2)$ each participant can obtain 8 by buying one unit of their favorite project. But every allocation satisfies

$$
(v_1+v_2)\cdot x=6(x_1+x_2)+4|x|\le 6+8=14<16.
$$

This certificate still works if the second constraint is replaced by $x_3\le1$. In that disjoint case, replacing each 8 by 6 makes the corresponding upper bound and required sum both 12. Indeed $(1/2,1/2,1)$ is then an equilibrium at prices $(1,0,1/2)$ and $(0,1,1/2)$. For each participant, twice the first cap inequality plus four times the personalized budget inequality bounds utility by 6, which the common allocation attains.

For a positive overlapping example, use singleton caps $(1/2,1,3/2)$ with $x_1+x_2\le3/2$ and $x_2+x_3\le2$, again at $T=2$. Both group bounds pass. Set valuations equal to prices $(1/4,1/2,3/4)$ and $(3/4,1/2,1/4)$ and use budgets $(9/8,7/8)$. At $(1/2,1/2,1)$ each participant spends their budget and therefore maximizes utility.

The [rational checker](verify.py) verifies these examples and independently tests the formula by enumerating vertices of the box cut by $|x|\le T$. Any vertex with a slack budget constraint is a box corner. At a tight budget constraint two coordinates strictly inside their intervals could be perturbed against one another, so there is at most one such coordinate. Thus it suffices to include the feasible corners and the intersections of box edges with $|x|=T$. Checking these points suffices because every row is linear.

For one and two projects the checker allows every nonempty subset to have no cap or a cap in $\{1/2,1,3/2,2\}$. For three projects the choices are no cap, 1 or 2. This gives $5+5^3+3^7=2317$ instances. The formula and vertex test agree on all of them, with 491 passing and 1,826 failing.
