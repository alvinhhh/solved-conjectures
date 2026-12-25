# Deciding full local stability

[Question and verification](README.md) · [Exact checks](verify.py)

## 1. The decision problem

For a strict ranking, write $A_i$ for the $i$th name of a set $A$ in that order. Voter $v$ **supports** a proposal $T$ of size $\ell$ against a committee $W$ of size $k\ge\ell$ if

$$
T_i\succeq_v W_i\quad(1\le i\le\ell),
\qquad T_j\succ_v W_j\quad\text{for some }j\le\ell.
$$

The subscripts depend on the voter. This is exactly the bijection test in [Aziz, Elkind, Faliszewski, Lackner and Skowron, Definition 3](https://arxiv.org/pdf/1701.08023#page=8). If a matching improves all ranks weakly, the $i$ best matched winners have $i$ distinct partners at least as good as $W_i$. A strict gain makes the sum of the ranks strictly smaller. Conversely, matching in sorted order works. The proposal may contain winners.

A committee is **fully locally stable** if every proposal of every size $1\le\ell\le k$ has at most $\ell n/(k+1)$ supporters, where $n$ is the number of voters. At size one this is ordinary local stability.

**Theorem.** Given a list of strict rankings and $k$, deciding whether a fully locally stable size-$k$ committee exists is $\Sigma_2^{\mathrm P}$-complete under polynomial-time many-one reductions. Hardness holds even if $k+1$ divides $n$ and an ordinarily locally stable committee is supplied.

[Immediately before Section 6](https://arxiv.org/pdf/1701.08023#page=20), Aziz et al. establish membership and predict completeness. We prove the matching hardness result. The authors give cyclic triples in [Theorem 4](https://arxiv.org/pdf/1701.08023#page=15) and use paired rotations and closed neighborhoods to check a **given** committee in [Theorem 5](https://arxiv.org/pdf/1701.08023#page=16). We use these ideas together. A pair of names for each existential variable allows a choice of committee. A voter for a graph vertex tests that choice along with the graph. We use the votes forcing the triples a second time to exclude large proposals.

Membership follows by choosing $W$, universally quantifying over $T$ and counting supporters in polynomial time. The extra supplied witness of ordinary local stability can itself be checked in polynomial time.

## 2. The quantifiers and the graph

Start with a CNF formula $F(X,Y)$ and ask whether some assignment of $X$ makes $F$ unsatisfiable in $Y$. This form is $\Sigma_2^{\mathrm P}$-complete. Indeed, given a polynomial-time predicate in an existential string $X$ and a universal string $Z$, use a polynomial-size circuit for its failure. Impose each gate's truth table by excluding the finitely many inconsistent local patterns with clauses and require its output to be true. The remaining variables $Y$ comprise $Z$ and the gate values. An extension exists exactly when there is a failure. Use bounded fan-in gates and build the circuit in polynomial time by unrolling the computation. Add an unused existential variable and a tautological clause if necessary. All clauses can be taken nonempty.

Write $s=|X|\ge1$. Use one layer with two truth labels for each variable in $X$ and one layer of literal **occurrences** for each clause. A truth label denotes the corresponding signed literal. Let $K\ge2$ be the number of layers and $q$ the total number of labels. Join labels of different layers unless their literals contradict one another. Write $N[v]$ for the closed neighborhood of $v$.

A **transversal** contains one label per layer. It is compatible with an assignment $a$ of $X$ if its truth labels agree with $a$. A compatible transversal clique exists exactly when $F(a,Y)$ has a satisfying extension. One direction selects a true literal from each clause. In the other, the chosen signed literals are consistent and can all be made true, extending $a$.

## 3. The election

Use the integers

$$
D=4(K+s+q+1),\qquad Q=100K^2(K+s+q+1),\qquad
k=K+1+s+2D,\qquad n=(k+1)Q.
$$

The candidates are the $q$ graph labels, $K+1$ names $w_0,\ldots,w_K$, a separate pair of **controls** $c_{i,0},c_{i,1}$ for each variable $i$ in $X$, and $D$ disjoint triples $(x_j,y_j,z_j)$. Put

$$
P=\{w_0,\ldots,w_K\}\cup\{x_j,y_j:1\le j\le D\},
\qquad L=|P|=k-s.
$$

A block in an order lists each of its names once. Fix arbitrary orders inside unspecified blocks and append all unlisted names in any strict order. Use these voters.

1. **Fixed names.** For each $w_i$, give $Q+1$ voters that favorite, then the rest of $P$, then all controls.
2. **Variable pairs.** For each variable, give $Q+1$ voters its two controls first, splitting the two orders as evenly as possible. Then place $P$ with $w_0$ last, then the other controls.
3. **Signals.** All signal voters put $w_0$ first. There are two kinds.
   * **Rotations.** Split $B=(K+1)Q-K+1$ voters as evenly as possible over the $K^2$ pairs of independent cyclic starts of the layers and the list $w_1,\ldots,w_K$. After $w_0$, interleave a whole layer, one name from the list, the next whole layer, the next name, and so on. Then come all controls, then all $x_j,y_j$, then all $z_j$.
   * **Data.** Give one voter to each graph label $v$. If $v$ is truth label $b$ for variable $i$, put the opposite control $c_{i,1-b}$ immediately after $w_0$ as a veto. Clause labels have no veto. Then come $N[v]$, all $w_1,\ldots,w_K$, the remaining graph labels, the remaining controls, all $x_j,y_j$, and finally all $z_j$.
4. **Triples.** Give triple $j$ a group of $m_j$ voters split as evenly as possible over the three cyclic orders of that triple at the top. Then list $P\setminus\{x_j,y_j\}$, then all controls, then the remaining names. Choose one global order on the controls. Split the **total** population of triple voters as evenly as possible between this order and its reverse, independently of their initial triples.

To obtain exactly $n$ voters, split $KQ+q+s+2$ as evenly as possible into $D$ nonnegative deficits and subtract each from $2Q$ to get $m_j$. Indeed the first three groups use $(K+1+s)(Q+1)+B+q$ voters. The deficit sum is at most $DQ/4$, and $Q/4$ is integral, so

$$
7Q/4\le m_j\le 2Q.
$$

The profile has polynomial size even with every ballot written out separately. A size-$\ell$ proposal needs at least $\ell Q+1$ supporters.


## 4. Ordinary stability encodes an assignment

Every ordinarily locally stable $W$ includes all $w_i$ and at least one control per variable. Otherwise one missing name beats all winners for $Q+1$ voters from the corresponding group.

Each triple also needs at least two winners. If none is elected, any of its names beats all winners for the whole group. If exactly one is elected, the name immediately preceding it in the cycle beats it in two of the three orders, hence beats all winners for at least $2\lfloor m_j/3\rfloor>Q$ voters. These lower bounds on seats exhaust $k$. In particular no graph label can be elected. The unique selected control for each variable defines an assignment $a$.

Conversely, for **any** $a$ put

$$
W(a)=P\cup\{c_{i,a_i}:i\in X\}.
$$

This committee is ordinarily locally stable. The only possible singleton supporters of a remaining control are the voters of its variable who put that control first, at most $\lceil(Q+1)/2\rceil\le Q$. A remaining $z_j$ is first for at most $\lceil m_j/3\rceil\le Q$ of its own voters. No other group prefers it to all winners. No graph label has singleton support. This gives the promised initial committee, for example by setting every bit to zero.

Suppose now that $F(a,Y)$ has a satisfying extension. Take its compatible transversal clique $U$ and propose $T=\{w_0\}\cup U$. This works against **every** ordinarily locally stable committee encoding $a$, whichever two names it takes per triple.

* Every rotation voter supports $T$. Each successive layer supplies a label ahead of the following winner $w_i$.
* Every data voter indexed by $v\in U$ supports $T$. The veto, if present, is unelected, and $U\subseteq N[v]$. After $w_0$, all $K$ labels precede the next $K$ winners.

These are $B+K=(K+1)Q+1$ votes. Thus full local stability requires an assignment with no satisfying extension.

## 5. Ruling out other proposals

Consider $W(a)$ for an assignment with no satisfying extension. We have disposed of singletons. The following observations apply to any $a$.

### Sizes from 2 through $L$

The fixed-name voters already have their absolute top $\ell$. If $T$ contains $z_j$, only its own triple group can support it, since everyone else ranks $z_j$ below every winner. This gives at most $2Q$ votes. Without any $z_j$, no triple voter supports $T$ either. After discarding its own $z_j$ the first $L$ names of that voter are all winners.

A variable voter needs the other control of that variable in $T$, since deleting it leaves the first $L$ names elected. No control of any other variable can enter $T$ for this voter, as it lies below the $\ell$th winner. Consequently at most one such group can help. Its voters have $w_0$ as their $(L+1)$st winner, so they cannot accept $w_0$ in $T$. Every signal voter requires $w_0$, the elected favorite. Thus variable support gives at most $Q+1$ votes and cannot combine with signal support.

It remains to consider signals alone. Their total $B+q$ is less than $(K+2)Q$. For $2\le\ell\le K$, if any rotation voter supports $T$, choose one name of $T$ other than $w_0$. It must be a label or a $w_i$. Its layer or its name, respectively, must occur in the first $\ell-1$ positions of its cyclic list, since the $(\ell-1)$st name of the rotated $w$ list is the $\ell$th winner. This restricts one cyclic start to $\ell-1$ choices. Even allowing every data vote, support is at most

$$
K(\ell-1)\left\lceil B/K^2\right\rceil+q
\le (\ell-1)(K+1)Q/K+K^2+q
\le \ell Q.
$$

The last inequality uses $(K-\ell+1)Q/K\ge Q/K\ge K^2+q$.

### The critical size $K+1$

Losing even one pair of rotation starts loses at least $\lfloor B/K^2\rfloor>q$ votes. With such a loss, even unanimous data support gives at most $B-\lfloor B/K^2\rfloor+q<B\le (K+1)Q$ votes. Thus a blocking proposal must win every pair. All voters of a given pair have the same comparison at this size. In particular, $T$ contains $w_0$ and $K$ other names from the layers and $w_1,\ldots,w_K$.

It must omit some $w_j$ or there is no strict improvement on the rotations. If it also misses a layer, start the two cyclic lists at that layer and $w_j$. Then its second name is strictly worse than $w_j$, the second winner. Therefore $T$ uses every layer and has the form $\{w_0\}\cup U$ for a transversal $U$.

For a data voter at $v$, an elected veto would be the second winner, better than every label. Otherwise this voter supports $T$ precisely when $U\subseteq N[v]$, since the remaining graph labels follow all $K$ names $w_1,\ldots,w_K$. Only $v$ from its own layer lies in $N[v]$, so the voter can help only if $v\in U$. A block requires **all** $K$ such voters, as $B+K-1=(K+1)Q$. Their veto tests force compatibility and their neighborhood tests force a clique. This contradicts the choice of $a$.

### Sizes larger than $L$

The same $2Q$ bound applies in the presence of any $z_j$. A graph label without any $z_j$ loses every triple voter. Otherwise $T$ consists solely of names from $P$ and controls. To gain a triple vote it must include **all** of $P$. Indeed, after ignoring the unavailable $z_j$, that voter's first $L$ names are exactly $P$, in both the full list and the committee. Matching these ranks weakly forces equality throughout this prefix.

The remaining $t=\ell-L$ slots compare controls. Write the elected controls' positions in the global control order as $a_1<\cdots<a_s$, and the proposed ones as $b_1<\cdots<b_t$. Forward support requires $b_i\le a_i$ for every $i$ and a strict inequality somewhere. Reverse support requires $b_i\ge a_{s-t+i}$ for every $i$. These are incompatible since $a_{s-t+i}\ge a_i$.

Thus in either case without a $z_j$, at least half the triple voters rounded down decline, at least $\lfloor7DQ/8\rfloor\ge sQ$. This suffices since $n-\ell Q\le sQ$. No proposal blocks $W(a)$.

Together the two directions prove the theorem. In fact every canonical $W(a)$ passes all sizes except possibly $K+1$, and at that size blocking is equivalent to satisfiability of $F(a,Y)$.

## 6. A distinction between two definitions

[Pierczyński and Skowron, Appendix A.1](https://comsoc-community.org/archive/comsoc-2023/comsoc/papers/paper51.pdf#page=16) state that ordinal core stability is equivalent to full local stability. If one uses their [Definition 1 and preference extension](https://comsoc-community.org/archive/comsoc-2023/comsoc/papers/paper51.pdf#page=4) literally, the threshold is at least $\ell n/k$ and the comparison is lexicographic. These conventions give a different decision test for a given committee, even on strict rankings.

* Let $k=3$ and $W=\{w,y,z\}$. Take three ballots $c y z w$, five $w c y z$, and four $y z w c$, best first. Maximum Pareto supports for sizes $1,2,3$ are $3,5,8$, below the respective blocking thresholds $4,7,10$. Yet $\{w,c\}$ wins lexicographically for the first eight voters, meeting the size-two Hare quota.
* Let $k=2$ and $W=\{w,y\}$. Take two ballots $c w y$ and three $w y c$. The two supporters of $\{c\}$ violate ordinary local stability. Maximum lexicographic supports are $2,2$, both below the respective Hare quotas $5/2,5$.

The theorem uses the original Pareto comparison and strict quota throughout.
