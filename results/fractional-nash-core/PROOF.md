# Every fractional Nash core gives the same voter utilities

[Question and references](README.md) · [Lean proof](../../lean/Nash.lean) · [Exact checks](verify.py)

**Theorem.** Let an election have finite sets of voters and candidates, a nonempty approval ballot per voter, and a nonnegative real budget. For any two fractional Nash core solutions, every voter receives the same total approved fraction. This proves the conjecture in Section 6 of [Goel, Jiang and Zhou, *Nash Core in Multiwinner Election*](https://arxiv.org/pdf/2609.00486v1#page=26). The conclusion also holds for arbitrary nonnegative linear valuations and positive real budgets whenever both solutions have finite log welfare.

Here and below, uniqueness concerns unweighted utilities. For example, a single voter approving both candidates, with budget one and both weights one, can receive any split of the unit between the two candidates. No uniqueness of the chosen fractions or weights is required.

## Direct proof

If there are no voters, the conclusion is vacuous. If the budget is zero, all feasible fractions are zero by nonnegativity. A negative budget admits no feasible committee. Henceforth assume a positive budget and at least one voter. Since each ballot is nonempty, there is at least one candidate.

Write $a_{ij}$ for the nonnegative value of candidate $j$ to voter $i$, taking values zero and one for approvals. Let $n$ count voters, $k>0$ be the budget, and $q=n/k$. A solution $(w,x)$ has $0<w_j\le1$, $0\le x_j\le1$, $\sum_j x_j\le k$ and $x_j=1$ if $w_j<1$. It maximizes
$$
\sum_i\log\left(\sum_j a_{ij}w_j z_j\right)
$$
at $z=x$ over all nonnegative $z$ with $\sum_j z_j\le k$, including vectors with some entries greater than one. Write $u_i=\sum_j a_{ij}w_j x_j$. Under nonempty approval ballots, taking the uniform comparator $z_j=k/m$ over the $m$ candidates rules out $u_i=0$, since log zero is minus infinity. Define personalized prices
$$
p_{ij}=a_{ij}w_j/u_i.
$$

Then $\sum_j p_{ij}x_j=1$ for every $i$. For $0 \le t<1$, the comparison vector $(1-t)x+tk e_j$ is feasible and retains positive utility for every voter. The endpoint may have zero utility for some voters. Differentiating from the right at zero gives $k\sum_i p_{ij}-n\le0$, so $\sum_i p_{ij}\le q$. Summing the nonnegative quantities $x_j(q-\sum_i p_{ij})$ over $j$ gives $q\sum_j x_j-n\le0$. Hence each vanishes. These are the price conditions in Goel et al., derived here directly.

Use primes for a second solution. For each candidate set
$$
D_j=\sum_i x_j p_{ij}\left(\log w_j-\log w'_j+\log u'_i-\log u_i\right).
$$
If $a_{ij}>0$, the bracket equals $\log(p_{ij}/p'_{ij})$. Otherwise both prices vanish. Applying $-\log t\ge1-t$ with equality only at $t=1$ gives
$$
D_j\ge x_j\sum_i (p_{ij}-p'_{ij})\ge0.
$$
In particular, if $D_j=0$, then $x_jp_{ij}=x_jp'_{ij}$ for every voter. Define $D'_j$ by interchanging the two solutions. Summing both ways cancels all voter log terms by the row equations and leaves
$$
\sum_j(D_j+D'_j)
=q\sum_j(x_j-x'_j)(\log w_j-\log w'_j)\le0.
$$
Indeed, $(x_j-x'_j)\log w_j\le0$, since a strictly negative logarithm requires $x_j=1$. The same inequality holds with primes exchanged. Both directed gaps vanish for each candidate. Since $q>0$, each of the two nonpositive weight terms vanishes separately as well. Thus $w_j=w'_j=1$ whenever $x_j\ne x'_j$.

Fix any voter. Using the equality conditions with primes exchanged,
$$
0=\sum_j(p_{ij}x_j-p'_{ij}x'_j)
=\sum_j p_{ij}(x_j-x'_j)
=\frac{1}{u_i}\sum_j a_{ij}(x_j-x'_j).
$$
The last step uses weight one on every changed coordinate. This is the required equality.

## Exact boundary example

The same election can have solutions with different supports, weights and weighted utilities. Take two voters with ballots $\{1\}$ and $\{2,3\}$, and budget two. For every $0<s\le1$ and $0\le t\le1$, take $w=(s,1,1)$ and $x=(1,t,1-t)$. The weighted Nash product of a comparator is $s z_1(z_2+z_3)\le s$ since $z_1+z_2+z_3\le2$ and the entries are nonnegative. Equality holds at $x$. The pairs $(s,t)=(1/2,1)$ and $(1/4,0)$ therefore give exact solutions whose first weighted utilities differ, whose selected supports differ, and whose unweighted utilities both equal $(1,1)$. The first voter's approval union has size exactly its proportional share, so this example uses the full Definition 3 domain beyond the sufficient condition of Assumption 1.
