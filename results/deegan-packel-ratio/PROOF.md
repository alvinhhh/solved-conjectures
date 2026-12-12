# The sharp Deegan–Packel power-to-proportion bound

Gafni, Lavi and Tennenholtz give bounds of 2 and 3 for the supremum of the aggregate power-to-proportion ratio in [§5, Definition 5.2 and Theorem 5.1](https://arxiv.org/pdf/2108.09216#page=13). They ask for tight bounds at the [end of §7](https://arxiv.org/pdf/2108.09216#page=19). The supremum is **2**.

The key comparison is between two sets of marked voters that differ by one label. When a minimal winning coalition has few unit voters, removing the marked label and filling the deficit with units gives enough coalitions to bound that label's share. Pairing the subsets separately for each label makes the count exact.

## Statement

Let $A$ be a finite set of $r$ labelled voters with positive integer weights $w_i$. Call these voters marked, and put $W=\sum_{i\in A}w_i$. There are also $m$ other labelled voters of weight one, called units. Fix an integer quota $1\le T\le W+m$.

A minimal winning coalition is a nonempty set of voters whose weight reaches $T$ and which falls below $T$ upon deletion of any member. The winning requirement excludes the empty set even though it has no member to delete. A minimal winning coalition exists because the full electorate wins and one can choose a winning coalition of least cardinality.

Under the [Deegan–Packel definition](https://www.jair.org/index.php/jair/article/download/13136/26720#page=13), choose a minimal winning coalition uniformly and divide one equally among its members. Write $\rho_A$ for the expected total share of the marked voters. We prove

$$
\rho_A\le \frac{2W}{W+m}.
$$

The paper's big voters have weights at least two. The inequality also permits marked voters of weight one. A marked unit retains its own label and counts toward $W$.

## Group the coalitions

Write $w(S)=\sum_{i\in S}w_i$ for $S\subseteq A$. If a minimal winning coalition has marked set $S$, its number of units must be

$$
\ell(S)=\max\{0,T-w(S)\}.
$$

Indeed, if any unit belongs to it, deleting that unit must leave a losing coalition, so its total weight is exactly $T$. Without units the coalition may exceed $T$.

Call $S$ valid if $\ell(S)\le m$ and adding $\ell(S)$ units to $S$ produces a minimal winning coalition. Every choice of that many unit labels then works. Let $C(S)=\binom m{\ell(S)}$ for a valid set and $C(S)=0$ otherwise. Define

$$
M(S)=\frac{C(S)}{|S|+\ell(S)},\qquad U(S)=\ell(S)M(S).
$$

The denominator is positive even for $S=\varnothing$, since then $\ell(S)=T>0$. Each member of $S$ receives $M(S)$ summed over the coalitions in this group. The units together receive $U(S)$. Thus the corresponding totals

$$
X=\sum_{S\subseteq A}|S|M(S),\qquad Y=\sum_{S\subseteq A}U(S)
$$

satisfy $X+Y=\sum_S C(S)>0$ and $\rho_A=X/(X+Y)$.

## Compare the two subsets for a fixed label

If $m\le W$, the bound follows from $\rho_A\le1$. Suppose $m>W$ and set $d=m-W$. Fix $i\in A$. Pair every $S\subseteq A$ missing $i$ with $S^+=S\cup\{i\}$. We claim

$$
dM(S^+)\le 2\bigl(U(S)+U(S^+)\bigr). \tag{1}
$$

If $S^+$ is invalid, the left side of (1) vanishes. Otherwise write $k=|S|$, $\ell=\ell(S^+)$ and $u=\ell(S)$.

**When $2\ell\ge d$**, we have $dM(S^+)\le 2\ell M(S^+)=2U(S^+)$.

**When $2\ell<d$**, removing $i$ leaves a losing coalition, so $w(S)+\ell<T$. Thus $u=T-w(S)>\ell$. Since the original coalition wins, $u\le\ell+w_i$. In particular

$$
u+\ell\le 2\ell+w_i<d+w_i\le m.
$$

We can therefore add $u$ units to $S$ to reach $T$ exactly. All weights are positive, so deleting any member brings the total below the quota. This proves $S$ is valid, including when the original coalition had no units and exceeded the quota.

The integers satisfy $\ell+1\le u\le m-\ell-1$. By symmetry of the binomial coefficients and their increase up to the middle of the row,

$$
\binom m{\ell+1}\le\binom m u.
$$

Also $d\le 2(m-\ell)$ since $2\ell<d\le m$. Finally $(\ell+1)(k+u)\le u(k+1+\ell)$ because the difference of right and left sides is $k(u-\ell-1)\ge0$. Combining these three estimates gives

$$
\begin{aligned}
dM(S^+)
&=\frac{d\binom m\ell}{k+1+\ell}\\
&\le\frac{2(m-\ell)\binom m\ell}{k+1+\ell}\\
&=\frac{2(\ell+1)\binom m{\ell+1}}{k+1+\ell}\\
&\le\frac{2u\binom m u}{k+u}=2U(S).
\end{aligned}
$$

This proves (1) in both cases.

## Sum the inequalities

For each fixed $i$, the pairs partition all marked subsets. Summing (1) therefore yields

$$
d\sum_{R\subseteq A,\,i\in R}M(R)\le 2Y.
$$

Now sum over $i$. Each $M(R)$ on the left occurs $|R|$ times. Every marked weight is a positive integer, so $r\le W$. Consequently

$$
(m-W)X=dX\le 2rY\le 2WY.
$$

Rearranging gives $(m+W)X\le 2W(X+Y)$. Division by the positive denominators proves the claim.

## Sharpness

To take a ratio assume $W>0$. In [Gafni, Lavi and Tennenholtz, Example 5.1](https://arxiv.org/pdf/2108.09216#page=13), one voter of weight $K\ge2$ faces $K-1$ units at quota $K$. The only minimal winning coalition is that voter alone. Its power divided by its weight proportion is

$$
\frac{1}{K/(2K-1)}=2-\frac1K.
$$

For any real $c<2$, choosing an integer $K\ge2$ with $K>1/(2-c)$ gives a ratio strictly above $c$. Hence 2 is the least upper bound both in the rationals and in the reals for the ratios of the original integer games.

This result bounds aggregate power relative to weight. It gives no guarantee on the power retained after splitting, as [Example 6.1](https://arxiv.org/pdf/2108.09216#page=16) illustrates. The proof uses equal unit weights and integer quotas throughout.
