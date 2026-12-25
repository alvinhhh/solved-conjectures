# Exact cost for raw Johnston and Deegan–Packel

## Statement

Freixas and Kurz, [§6, Lemmas 15–16 and Corollaries 9–10](https://arxiv.org/pdf/1411.0944v1#page=21), give exact small values, lower bounds and a limit for the cost of blending these two scores. For $n\ge2$, put
$$
 f_n(k)=1-\frac{n+k+1}{(k+1)(n-k)},\qquad 1\le k<n.
$$

**Theorem 1.** Among weighted games on at most $n$ players the exact least share of raw Johnston guaranteeing local monotonicity of its blend with raw Deegan–Packel is
$$
 \boxed{c_n=\max\big(\{0\}\cup\{f_n(k):1\le k<n\}\big).}
$$
The same answer holds for strong weighted games. For proper weighted games omit $k=1$ from the maximum. This changes only $n=5$, from $1/8$ to $1/9$. For one player every cost is zero.

In particular, at $n=9$ the cost is $11/24$, improving the $11/25$ lower bound in Lemma 15. At $n=10$ the $1/2$ lower bound is exact. As $n\to\infty$,
$$
 1-c_n\sim\frac{3+2\sqrt 2}{n}.
$$
The limiting statement $c_n\to1$ itself is already Corollary 10. This finite-size problem is distinct from the paper's Conjecture 1 on Banzhaf and Public Good.

We prove a more general description of the admissible mixtures. It uses only the four scores below and does not concern either shift score.

## Definitions

A simple game on $N$ has an upward-closed family of winning coalitions, with $\varnothing$ losing and $N$ winning. A weighted game uses nonnegative weights and a positive quota, reached or exceeded exactly by the winners. A game is proper if no two winners are disjoint and strong if the complement of every loser wins. A player $i$ dominates $j$ if for $T\subseteq N\setminus\{i,j\}$, a win by $T+j$ implies a win by $T+i$, where $+$ adjoins a player. In a weighted game $w_i\ge w_j$ suffices. Local monotonicity asks that the higher-weight player receive at least as high a score.

A player is critical in a winner if removing that player loses. A minimal winner has all its members critical. For each winner $S$ with $h(S)$ critical players, the **raw** scores award the following sums over coalitions.

* Banzhaf $B$ gives each critical player one.
* Johnston $J$ gives each critical player $1/h(S)$. A coalition with no critical player contributes zero.
* Public Good $P$ gives each member of a minimal winner one.
* Deegan–Packel $D$ gives each member of a minimal winner $1/|S|$.

See [Definitions 8 and 9](https://arxiv.org/pdf/1411.0944v1#page=5) and [Definitions 13 and 14](https://arxiv.org/pdf/1411.0944v1#page=11). No division by total scores is made. For the pair in Theorem 1 the cost is the least $\beta\in[0,1]$ for which every $\alpha J+(1-\alpha)D$ with $\beta\le\alpha\le1$ works in every game in the class with at most $n$ players.

## The four-score region

**Theorem 2.** For nonnegative $b,u,p,v$ with sum one, let
$$
 F=bB+uJ+pP+vD.
$$
Then $F$ respects local monotonicity on all weighted games of at most $n$ players if and only if for each $1\le k<n$, writing $r=n-k-1$,
$$
 \boxed{\displaystyle
 (r-1)p+\left(\frac r{k+1}-\frac1k\right)v
 \ \le\ 2b+\left(\frac2k+\frac r{k(k+1)}\right)u.}\tag{1}
$$
For proper weighted games the same characterization holds with $2\le k<n$. In either case the inequalities even suffice for all dominant pairs in the corresponding class of simple games.

### Upper bound

Use $n$ for the actual size for now. Fix distinct $i,j$ with $i$ dominating $j$. We bound $F_j-F_i$. Only coalitions containing at least one of them matter. Group $T+i,T+j,T+i+j$ together for each $T\subseteq M=N\setminus\{i,j\}$.

Write $\mathcal W=\{T:T+i\text{ wins},\ T+j\text{ loses}\}$. For $T\in\mathcal W$ put $k=|T|+1$. Then $T$ loses. In $T+i$ player $i$ is critical. In $T+i+j$ player $i$ is critical and $j$ is not. Thus the group contributes exactly $-2$ to $B_j-B_i$ and at most $-2/k$ to $J_j-J_i$, since each of the two winners has at most $k$ critical members. If $T+i$ is minimal, the group also contributes $-1$ to $P_j-P_i$ and $-1/k$ to $D_j-D_i$.

If $T\in\mathcal W$ and $T+i$ is nonminimal, some $x\in T$ can be deleted leaving a win. Then $T-x\in\mathcal W$ by monotonicity, $k\ge2$, and $T+i$ has at most $k-1$ critical players. Its additional contribution to $J_j-J_i$ is at most
$$
 -\frac1{k-1}+\frac1k=-\frac1{k(k-1)}. \tag{2}
$$

Outside $\mathcal W$, both replacements lose or both win. A winner $T+i+j$ contributes equally to the two players in either case. If both replacements lose there is no difference. If both win, $i$ and $j$ are either both critical in their respective replacements, or neither is. In the former case every $x\in T$ critical in $T+i$ is also critical in $T+j$ by dominance. Hence the Johnston contribution to $J_j-J_i$ is nonpositive. Also if $T+i$ is minimal then $T+j$ is minimal.

Consequently the only remaining groups with a possible positive contribution are
$$
 \mathcal A=\{U:U+j\text{ is minimal winning and }U+i\text{ is winning but nonminimal}\}.
$$
For each $U\in\mathcal A$ choose $x\in U$ whose deletion leaves $U+i$ winning. Such $x$ exists because $U$ loses. Then $T=U-x\in\mathcal W$. With $k=|T|+1$, the two winners $U+i,U+j$ have respectively at most $k$ and exactly $k+1$ critical players. Their group contributes at most
$$
 p+\frac v{k+1}-\frac{u}{k(k+1)}\le
 z_k,\qquad z_k:=\max\left(0,p+\frac v{k+1}-\frac{u}{k(k+1)}\right).
$$

**Counting the extensions.** Each $T\in\mathcal W$ has exactly $r=n-k-1$ possible one-player extensions in $M$. Assign each such edge the amount $z_k$. Each $U\in\mathcal A$ uses its chosen incoming edge to cover its upper bound. For every $T\in\mathcal W$ with $T+i$ nonminimal, use the edge from the predecessor in (2) to $T$. These choices are all distinct because their targets are distinct and $\mathcal W\cap\mathcal A=\varnothing$. For this second use,
$$
 z_{k-1}+\frac{u}{k(k-1)}\ \ge\ p+\frac vk .
$$
Thus the incoming edge plus the extra Johnston decrease in (2) compensate for the missing minimal-winner subtraction. Adding the nonnegative amounts on any unused edges yields
$$
 F_j-F_i\le
 \sum_{T\in\mathcal W}
 \left[(n-k-1)z_k-2b-\frac{2u}k-p-\frac vk\right],
 \qquad k=|T|+1. \tag{3}
$$
When $z_k=0$ the summand is nonpositive. Otherwise nonpositivity is exactly (1). For a smaller electorate the same bound follows since $z_k\ge0$ and the number of extensions can only decrease.

In a proper game the only way $k=1$ can appear is if $\{i\}$ wins. Then every winner contains $i$, so any minimal winner containing $j$ contains $i$ as well. Both $P,D$ favor $i$ weakly, and the preceding group comparison already gives the same for $B,J$. This allows omission of $k=1$.

### Sharpness

For each $1\le k<n$ use the weighted game
$$
 [\,k(k+1)\,;\ (k+1)^{[k]},\ k^{[n-k]}\,], \tag{4}
$$
where bracketed superscripts are multiplicities. Let $H$ be the $k$ heavier voters, $i\in H$ and $j\notin H$. The winners are exactly $H$ and all sets of size at least $k+1$. The sole member of $\mathcal W$ is $H-i$. Both $H$ and $H+j$ have exactly $k$ critical players, namely $H$. The $r$ possible extensions of $H-i$ yield groups with $U+j$ minimal and $U+i$ having precisely the $k$ voters of $H$ critical. All other groups cancel. Indeed the other winning size-$(k+1)$ replacements are both minimal, and larger replacements have a winning common base. Therefore
$$
 B_i-B_j=2,\quad J_i-J_j=\frac2k+\frac r{k(k+1)},\quad
 P_j-P_i=r-1,\quad D_j-D_i=\frac r{k+1}-\frac1k. \tag{5}
$$
These comparisons force every inequality in (1). For $n=2k+1$ this is the family of Freixas and Kurz, Lemma 16. Varying $k$ independently of $n$ is essential for the optimum.

For $k\ge2$, another game realizing (5) uses $k-1$ veto players of weight $n$, player $i$ of weight $2$, and $n-k$ players of weight $1$, one of them $j$. Set the quota to $(k-1)n+2$. All veto players are needed, and one needs in addition $i$ or at least two light players. This game is proper. The sole member of $\mathcal W$ is the set of veto players. Adding any one of the $r$ other light players gives precisely the two critical counts used above. Without all veto players both replacements lose, and with all veto players and at least two lights the base already wins. Hence (5) holds here too. This proves Theorem 2.

## Deducing the two-score cost

Take $b=p=0,\ u=\alpha,\ v=1-\alpha$ in (1). Multiplying by $k(k+1)$ and collecting terms yields
$$
 (k+1)(n-k)\alpha\ge k(n-k-1)-k-1,
$$
equivalently $\alpha\ge f_n(k)$. This proves the weighted and proper claims. Through four voters all costs vanish. At five voters the best unrestricted and proper values are $f_5(1)=1/8$ and $f_5(2)=1/9$. For $n\ge6$ the index $k=1$ can be omitted since
$$
 f_n(2)-f_n(1)=\frac{n^2-4n-6}{6(n-1)(n-2)}>0.
$$

For the strong claim, reflecting $k$ to $n-1-k$ preserves the denominator of $1-f_n(k)$ and decreases its numerator whenever $k>(n-1)/2$. The endpoint $k=n-1$ gives a negative value of $f_n(k)$. Thus any positive maximum occurs at $k\le(n-1)/2$. Game (4) then has total weight $k(n+1)\ge 2k(k+1)$ and is strong. This proves Theorem 1.

For the asymptotic, write $x=(k+1)/(n+1)$. Then
$$
 (n+1)(1-f_n(k))=\frac{n}{n+1}\frac1x+
 \frac{2n+1}{n+1}\frac1{1-x}.
$$
The continuous minimum of $a/x+b/(1-x)$ for $a,b>0$ is $(\sqrt a+\sqrt b)^2$ at $x=\sqrt a/(\sqrt a+\sqrt b)$. This gives a lower bound tending to $3+2\sqrt2$, matched in the limit by taking the nearest grid point to $\sqrt2-1$. In particular only the two neighboring integers of the finite continuous minimizer need be tested, with the range clipped to the allowed $k$.

## Other pairs

Theorem 2 immediately yields the exact costs of raw Banzhaf with Deegan–Packel and raw Johnston with Public Good. In the former case $g(k)=r/(k+1)-1/k=n/(k+1)-1-1/k$ is maximal at $k=1$ for $n\ge3$, since $g(k)-g(k+1)=(nk-k-2)/(k(k+1)(k+2))\ge0$. Thus the weighted cost is $\max(0,(n-4)/n)$, also valid for $n=2$. In the latter case the weighted cost is
$$
 \max\left(\{0\}\cup
 \left\{\frac{(n-k-2)k(k+1)}{(n-k-2)k(k+1)+n+k+1}:1\le k\le n-3\right\}\right).
$$
Both statements concern raw scores, just as in Theorem 1.
