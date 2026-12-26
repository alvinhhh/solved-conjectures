# Pure equilibrium existence in the ordered project game

[Question and scope](README.md) · [Party-list elections](PROOF.md) · [Unit-cost elections](UNIT.md)

**Theorem.** With positive integer costs and budget encoded in binary, deciding pure Nash equilibrium existence is $\Sigma_2^p$-complete under polynomial-time many-one reductions for **both BasicAV and cost-utility MES, even with two proposers and a single voter approving every project**. Five consecutive blocks of ownership, Alice–Bob–Alice–Bob–Alice, suffice. Blocks 3 and 4 contain one project each.

This settles the second-level complexity question raised after [Theorem 4.2 of *Project Submission Games in Participatory Budgeting*](https://arxiv.org/pdf/2508.09741v2#page=4) for these two rules. We use the unrestricted submission model of [§§2–3](https://arxiv.org/pdf/2508.09741v2#page=2). Each proposer submits any nonempty subset of their projects. Utility is the sum of the costs of their funded projects. With one voter approving everything, BasicAV scans the submitted projects in tie-breaking order and funds each project that fits. For cost-utility MES every affordable project has minimum $\rho=1$, the voter's balance equals the remaining budget, and an unaffordable project stays unaffordable. Thus it implements the same scan. Use one total priority order over all potential projects, restricted to the submitted projects in each election. Supply the order below, or realize it under fixed lexicographic priority by assigning distinct equal-width numerical labels. The reduction uses control of the order through these labels.

The scan on these restricted instances takes polynomial time. Existentially guessing a legal profile and universally testing all unilateral replacements for absence of strict improvement gives membership in $\Sigma_2^p$.

The idea for hardness is to place Alice's project of cost $K+1$ immediately before Bob's project of cost $K$. With Alice's project submitted, Bob can improve on his baseline payoff only if hers fails and his fits. This tests a single exact subset sum. Alice's project is unfunded against the baseline, and omitting it cannot prevent a deviation that hits the exact sum.

## An assignment and a target

Take a CNF $F(X,Y)$ with clauses of width at most three. Ask whether there exists an assignment $X$ with **no** satisfying extension $Y$. This problem is $\Sigma_2^p$-hard. For a language given by $\exists X\,\forall Z\,R(w,X,Z)$ with a polynomial-time predicate, construct a polynomial-size circuit for $\neg R(w,X,Z)$, encode each fan-in-two Boolean gate by clauses of width at most three enforcing its truth table, and require output one. Put $Z$ and all gate variables in $Y$. A satisfying extension then exists exactly for an $X$ having a counterexample $Z$. Add an unused distinguished bit if necessary so that $r=|X|\ge 1$.

Define

$$
 d_i=4\cdot 2^i\quad(0\le i<r),\qquad
 M=\sum_i d_i=4(2^r-1),\qquad x=\sum_i d_i X_i.
$$

We construct positive multiples of four $w_1,\ldots,w_n,T$ with every $w_j>2M+2$, such that

$$
 \exists J\subseteq[n]\quad x+\sum_{j\in J}w_j=T
 \quad\Longleftrightarrow\quad
 \exists Y\ F(X,Y).
 \tag{1}
$$

Use one decimal position per variable and one per clause. For each variable create two integers, one for each truth value. In its variable position each has digit 1. In a clause position its digit is the number of occurrences that this truth value satisfies in that clause. For each clause create two more integers with only a 1 or a 2 in that clause position. All unspecified digits are zero. Denote the integers by $a_j$ and the target with variable digits 1 and clause digits 4 by $D$.

Even summing all integers gives digits at most 2 in variable positions and 6 in clause positions. Thus equality to $D$ chooses exactly one truth value per variable. Each clause digit can reach 4 using its two extra integers exactly when at least one occurrence is satisfied.

Let $q_j=d_i$ on the false choice of $X_i$ and zero elsewhere. Set

$$
 L=2M+4,\qquad w_j=L a_j+q_j,\qquad T=LD+M .
$$

All $a_j$ are positive, so $w_j\ge L>2M+2$. Since $x+\sum_{j\in J}q_j\le 2M<L$, the equality in (1) requires exactly $\sum_{j\in J}a_j=D$ and $\sum_{j\in J}q_j=M-x$. The latter forces precisely the false choices complementary to the bits set in $x/4$. This proves (1).

## The ordered game

Write

$$
 S=\sum_j w_j,\qquad A=2M+2,\qquad b=T+S,\qquad
 B=A+b,\qquad K=A+S=B-T .
$$

Use budget $B$. Each entry is a distinct project, including equal-cost copies. The first project of block 2 precedes all items in that block.

| Priority block | Owner | Costs in order |
|---:|---|---|
| 1 | Alice | One early copy of each $d_i$, then $M+1$ |
| 2 | Bob | Baseline $b$, then one item of cost $w_j$ for each $j$ |
| 3 | Alice | $K+1$ |
| 4 | Bob | $K$ |
| 5 | Alice | $M+2$, then one late copy of each $d_i$ |

All costs are positive and at most $B$, in particular $K+1=B-T+1\le B$. There are $2r+n+5$ projects. The decimal encoding uses linearly many positions, and all numbers have polynomial bit length.

### Every equilibrium encodes an assignment

All of block 1 together costs $2M+1=A-1$. Alice can secure this amount, and Bob's baseline always fits when submitted. Consequently in any equilibrium

$$
 b\le u_B\le B-(A-1)=b+1 .
 \tag{2}
$$

Without a funded baseline, Bob earns at most $S<b$ if his $K$ is unfunded. If it is funded he earns $K$ plus a sum of items, hence $2\bmod 4$ since $A\equiv 2\bmod 4$ and $S\equiv0\bmod4$. But $b\equiv0\bmod4$, so neither endpoint in (2) is possible. **Every equilibrium funds the baseline.**

Whenever Bob submits the baseline, every other Bob project and Alice's $K+1$ cost more than $A=B-b$ and fail, independently of Alice's strategy. Thus Bob earns exactly $b$. Alice can attain the upper bound $A$ by submitting $M+2$ and all late bits. In every best response she must fund $M+2$, since without it her payoff is 0 or 1 modulo four. She cannot also submit $M+1$, which would be funded in block 1 and bring those two costs alone to $2M+3>A$. Thus her funded early bits encode some $X$ with total $x$, and her funded late bits total $M-x$. Additional late projects may be submitted and fail. Only the funded late subset must be complementary, and failures there cannot affect Bob’s preceding decisions. Conversely, any $X$ can be realized by submitting its early bits, the complementary late bits and $M+2$, with or without the project $K+1$.

### The exact test for a profitable deviation

Fix such an Alice strategy. Bob cannot improve while submitting the baseline. If he omits it, all submitted items fit, since their sum $y$ is at most $S$ and $x+S\le B$. He needs his project $K$ to improve, since $S<b$.

Suppose Alice submits $K+1$. If it is funded, Bob can earn at most $B-(K+1)<b$, as $K+1>A$. Otherwise, to improve Bob needs both failure of $K+1$ and success of $K$. At the start of block 3 the remaining capacity is $B-x-y$. The two conditions are exactly

$$
 K\le B-x-y<K+1
 \quad\Longleftrightarrow\quad x+y=T .
 \tag{3}
$$

When $x+y=T$, Bob can submit just those items and $K$. His payoff is

$$
 y+K=B-x=b+(A-x)>b
$$

since $x\le M<A$. **This deviation also works if Alice omits $K+1$**, because at equality it would have failed anyway. Later Alice projects cannot affect Bob's payoff.

If some $X$ has no satisfying extension, let Alice realize it as above and include $K+1$. Let Bob submit just the baseline. Alice is best responding and (1)–(3) exclude every profitable Bob deviation. Conversely, any equilibrium encodes an $X$, and any satisfying extension of that $X$ would give Bob the strict improvement just exhibited, irrespective of unfunded submissions. Therefore an equilibrium exists exactly for a yes instance of the quantified problem. $\square$

## Direct check

[ordered.py](ordered.py) constructs the games, scans every nonempty strategy pair, and computes both players' best replies from the resulting payoffs. It compares the entire set of early bit patterns appearing at equilibria with the assignments having no satisfying extension, evaluated directly by truth tables. It makes no restriction on failed or additional submissions.

The check passed on **58 formulas and 3,060,378 full profiles**. The first 55 formulas have one distinguished and one auxiliary variable and zero, one or two clauses chosen with repetition from the nine clauses containing each variable positively, negatively or not at all. The other three use two distinguished variables and one auxiliary variable, covering three-literal clauses, repeated literals and a tautology.
