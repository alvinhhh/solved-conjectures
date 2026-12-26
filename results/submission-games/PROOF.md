# Two disjoint voters, one approving a single project

[Question and scope](README.md) · [One voter](SINGLE.md) · [Ordered elections](ORDERED.md) · [Unit costs](UNIT.md)

**Theorem.** Pure Nash equilibrium existence under sequential Phragmén is
$\Sigma_2^p$-complete with two proposers and two voters having disjoint
approval sets, even when one voter approves just one project. Every
project has exactly one approving voter. Costs and the budget are
positive binary integers, every project is individually affordable, and
the construction works for every fixed tie priority.

Each proposer submits any nonempty subset of their own projects and
earns the sum of costs of the funded ones. In a single voter's row the
submitted projects reach their thresholds in nondecreasing cost order,
at cumulative cost, until the first failure. The rule drops a failed project, keeping the supporters’ balances unchanged. After that no later project
in that row can fit the decreasing public budget. Merging the two rows
therefore takes polynomial time. Guess a profile and universally check
that no unilateral replacement strictly improves the deviator's payoff
to get membership.

## Numerical source

Given a CNF $F(X,Y)$ of clause width at most three, ask whether some assignment
to $X$ has no satisfying extension to $Y$. This is $\Sigma_2^p$-hard
by encoding the circuit for rejection in an $\exists X\,\forall Z$ polynomial-time test, requiring the output to be one and
putting the gate variables with the universal string in $Y$. Assume
$r=|X|\ge1$ and at least one clause, adding an unused bit and a tautology
if needed. Each clause has at most three literal occurrences, counting any repeats.

Put $d_i=4\cdot 2^i$ for $0\le i<r$, $M=\sum_i d_i$, and
$x=\sum_i d_i X_i$. We use positive multiples of four $w_1,\dots,w_n,T$
with $S=\sum_j w_j$ such that
$$
 \exists I\subseteq[n]\quad x+\sum_{j\in I}w_j=T
 \quad\Longleftrightarrow\quad \exists Y\,F(X,Y),
 \qquad 2T-S>M+1. \tag{1}
$$
To obtain these numbers, give each variable a decimal column and two
choices. Both choices have a 1 in its column. In each clause column a
choice contributes the number of literal occurrences made true by that
choice. Add two numbers per clause containing only a 1 or a 2 in its
column. Call the resulting numbers $a_j$, and let $A$ be the target
having 1 in every variable column and 4 in every clause column. Each
column sums to at most 6 over the entire list. Thus equality to $A$
chooses one truth value per variable and allows a clause to reach 4
exactly when it is satisfied. Also $2A-\sum_j a_j\ge2$, since the
variable columns cancel and each clause contributes at least 2 times
its place value.

Set $L=2M+4$, $T=LA+M$ and $w_j=La_j+v_j$, where $v_j=d_i$ on
the false choice of $X_i$ and zero otherwise. Since $x+\sum_{j\in I}v_j\le2M<L$, equality requires the high target $A$ and exactly the false
choices complementary to $x/4$. Moreover $\sum_j v_j=M$, so
$2T-S=L(2A-\sum_j a_j)+M\ge 2L+M$. This proves (1).

## Projects

Define
$$
\begin{aligned}
 P&=2T-S-M-1,& C&=4(1+S+T+M+P),\\
 f&=r+1,& q&=2f+1,\\
 D&=(f+1)C+T-1,& B&=D+fC+T,\\
 a&=qC+M+P. &&
\end{aligned}
$$
Here $P>0$, $D>S$ and $B=qC+2T-1=a+S$. Use budget $B$.

| Voter | Alice | Bob |
|---|---|---|
| 1 | one of each $d_i$, $q$ copies of $C$, one of each $C+d_i$, one $C+P$ | one item $w_j$ per $j$ |
| 2 | none | one key $D$ |

Every copy is a separate project. On row one the bits and items all
precede the large projects of cost at least $C$. They cost at most
$M+S<C$ together, so every submitted bit and item is funded before
the key, regardless of the profile. In particular Bob can secure $S$
by submitting all items alone.

## Exact test

Fix any Alice submission with bit total $x$ and at least $f+1$ plain
copies of $C$. Let Bob submit the key and items of total $y$, possibly
zero. The first $f$ plain copies arrive by
$$
 s=fC+x+y\le fC+M+S<D .
$$
Every threshold before $D$ is funded since row one alone is active and
$D<B$. The next plain copy arrives at $s+C$, and the budget available
for row one if the key is to fit is $B-D=fC+T$.

* If $x+y<T$, the difference is at least four. Thus $s+C<D$, and
  $s+C>fC+T$ because $C>T$. The extra copy prevents the key.
* If $x+y>T$, already $s>fC+T$, preventing the key.
* If $x+y=T$, then $s=fC+T$ and $s+C=D+1$. The key fits exactly.

Thus the key is funded precisely at equality. If it fails, it leaves the first voter’s clock and the remaining public budget unchanged. There is no critical tie.
Additional large projects in Alice's submission do not affect the test.
At equality Bob strictly improves on $S$ since $D>S$.

## Equilibria

For any $X$ Alice can submit its bits, $C+P$, and $C+d_i$ for each
zero bit, filling up to $q$ large projects with plain copies of $C$.
This costs exactly $a$, and at least $q-(r+1)=f+1$ plain copies are
present. Without a funded key the entire submission fits, since
$a+y\le a+S=B$.

Against each fixed Bob submission Alice can therefore attain $a$.
If the key is submitted, choose $x=0$ or $x=4$ to avoid $x+y=T$.
Both choices exist since $r\ge1$. Without a key either works. This choice can depend on Bob’s submission. Together
with Bob's guarantee, this forces equilibrium payoffs to be $(a,S)$.

In any equilibrium Alice consequently funds exactly $q$ large projects.
Indeed, the total of the early bits and all possible increments above
$C$ is at most $2M+P<C$, so the number funded is $\lfloor a/C\rfloor$.
Only $r+1$ large projects have a positive increment. She must therefore
have submitted at least $f+1$ plain copies. Her funded early bits encode
some $X$. If that assignment has a satisfying extension, (1) gives Bob
items totalling $T-x$. Submitting these and the key strictly improves
his payoff by the exact test. This rules out any such equilibrium,
including submissions with extra unfunded projects.

Conversely, for an $X$ with no satisfying extension take Alice's
specified submission and let Bob submit all items alone. Alice earns
$a$ and cannot improve because Bob's items are guaranteed. Bob cannot
improve without the key, and (1) and the exact test exclude every
deviation funding it. This profile is an equilibrium.

There are $n+4r+5$ projects. All numbers have polynomial bit length,
and all the large projects are individually affordable since $C+P<2C<B$.
This completes the reduction. $\square$

## Small direct checks

[verify.py](verify.py) constructs games from six
formulas and enumerates all nonempty submissions up to permutation of
Alice's identical plain copies. It merges the two rows' cumulative
thresholds and computes both best-response tables. For both voter tie
orders the equilibrium bit totals agreed with the truth tables across
48,694 strategy pairs per order.

| Formula | Distinguished variables | Pairs per order | Equilibrium bit totals |
|---|---|---:|---|
| $X_0$ | $X_0$ | 1,457 | 0 |
| $\neg X_0$ | $X_0$ | 1,457 | 4 |
| $X_0\lor\neg X_0$ | $X_0$ | 1,457 | none |
| $X_0\land\neg X_0$ | $X_0$ | 5,969 | 0, 4 |
| $X_0\lor Y$ | $X_0$ | 5,969 | none |
| $X_0\lor\neg X_1$ | $X_0,X_1$ | 32,385 | 8 |
