# Preserving a pairwise maximin share bound under cloning

[Question and scope](README.md) · [Exact checks](verify.py)

Let $O$ be a finite set of indivisible goods. Agent $i$ has positive additive values $v_i$. Write $\mu_i(B)$ for the maximum, over all two-partitions of $B$, of the smaller part value according to $i$. Empty parts are allowed. A complete allocation $A$ is $\alpha$-PMMS if for every ordered pair $i\ne j$,

$$v_i(A_i)\ge\alpha\mu_i(A_i\cup A_j).$$

The optimal factor is the largest such $\alpha\in[0,1]$ achievable by any allocation. This convention automatically accepts comparisons with zero benchmark.

**Results.** At every $n\ge6$ there is a positive additive instance with $n+19$ goods and optimal factor exactly $(\sqrt{79}-5)/4$. At every $n\ge3$ there is a positive integer additive instance with $n+6$ goods and optimal factor exactly $87151/88293$, obtained by extending Wang's matrix. These settle the two lifting questions after [Wu, Hou and Dong, Corollary 2, p. 7](https://arxiv.org/pdf/2612.14349v1#page=7). The constructions use their cloning operation. The new step is to apply a fairness test **in the other direction**, from a second agent to a clone.

## A sufficient condition for exact preservation

Start with $n_0\ge2$ agents and more than $n_0$ goods. Suppose the optimal factor is $q\in(0,1)$. Select a row $w$ of the valuation matrix, with total $S=w(O)$ and minimum entry $b$. For every row $v_j$, including $w$, put

$$D_j=\sum_{g\in O}\max\{v_j(g)-w(g),0\}.$$

Suppose there is a number $L\ge0$ such that

$$L\le q(L+b),\qquad S-L+D_j<q\,t_j\quad\text{for every }j,$$

where for each $j$ we exhibit a two-partition of $O$ with both sides worth at least $t_j$ to that row. These partitions may differ.

Add $k\ge0$ new agents and $k$ special goods. The selected agent and the $k$ new agents are the **clones**. They use $w$ on old goods and value each special at $H$, with $qH\ge S$. Every other agent retains its old row and values each special at a positive $c_j$ strictly below $q$ times its least old weight. This is the construction of [Wu, Hou and Dong, Theorem 6](https://arxiv.org/pdf/2612.14349v1#page=6).

**Claim.** The optimal factor is still $q$.

**Attainment.** Extend any $q$-PMMS allocation of the old instance by giving the new agents one special each. For an old agent comparing to a singleton special, one side of every split excludes the special, so its value is at most the agent's own value. A new agent comparing to an old bundle sees a side of value at most $S\le H$. Between new agents the split benchmark is $H$.

**Exclusion of mixed bundles.** Suppose an allocation is $\alpha$-PMMS for some $\alpha>q$. At least one clone $i$ holds no special, since there are only $k$ specials. Write $X=A_i$ and $u=w(X)$. At least $n_0$ agents have no special, so we can choose a second one $j\ne i$.

Suppose some bundle contains a special and any other good. Compare $i$ to its holder, isolating that special on one side of a split. The other side contains $X$ and a good worth at least $b$, since $H\ge S$. Thus

$$u\ge\alpha\min\{H,u+b\}.$$

As $\alpha H>qH\ge S\ge u$, this forces $u>q(u+b)$, hence $u>L$ by $L\le q(L+b)$ and $q<1$.

Write $Y=A_j$, $y=v_j(Y)$ and $r=v_j(O\setminus X)$. The one-sided weight differences bound the value of the complement.

$$y\le r\le S-u+D_j<S-L+D_j<q\,t_j.$$

Now restrict the exhibited partition for $j$ to $X\cup Y$. The total value discarded is exactly $r-y$, so **each** part still has value at least $t_j-r+y$. But

$$q(t_j-r+y)-y=qt_j-r+(1-q)(r-y)>0.$$

This contradicts even $q$-PMMS for $j$ against $i$. In particular, two specials in the same bundle are also excluded.

**Projection.** Every special now occupies a singleton bundle. More than $n_0$ old goods remain in $n_0$ bundles, one of which contains at least two old goods. If a nonclone holds a special, comparing to this bundle and putting an old good on each side contradicts the bound on $c_j$. Thus exactly $k$ clones hold the specials. Delete them and their goods. The remaining agents reproduce the original rows, with one copy of $w$, and all their mutual comparisons are unchanged. This contradicts optimality of $q$ in the original instance. The argument includes $k=0$.

## Feldman and Nissan, surplus 19

Use [Feldman and Nissan, Theorem 5.2, pp. 18–19 and Appendix C](https://arxiv.org/pdf/2612.06515v1#page=18). Their six-agent instance has optimal factor $q=(\sqrt{79}-5)/4$. Set $a=4q-3$, $b=16(1-q)$. There are five goods each of types A and B, and fifteen of type C. Three agents give the three types values $(a,b,1)$, and three give them $(b,a,1)$. Select the first row.

We use $L=15$, $H=23$ and $c_j=1/4$. Squaring the rational endpoints gives $0.972<q<0.973$, so $0.888<a<0.892$ and $0.432<b<0.448$. Thus $b$ is the minimum, $S=80-60q<21.68$, $qH>S$ and $qb>1/4$. Also $q(L+b)-L=(1-q)(16q-15)>0$.

A split into counts $(3,2,7)$ and $(2,3,8)$ gives both rows more than 10 on each side. The largest $D_j$ is $5(a-b)<2.30$, so

$$S-L+D_j<21.68-15+2.30=8.98<10q.$$

The claim gives the exact optimum for every $n=6+k$, with $25+k=n+19$ goods. The base uses real weights. In particular, the positive integer infimum at this size is at most $q$ by approximating all entries by positive rationals and clearing denominators. For a fixed allocation, every pair with at least two pooled goods has a positive continuous benchmark in a neighborhood of these positive weights. Smaller pools impose no constraint. Finite minima and maxima therefore give continuity of the optimal factor. This approximation does not assert integer attainment of the irrational value.

## Wang, surplus 6

Use Wang's Table 2 in the row and column order reproduced by [Wu, Hou and Dong, Appendix C.6](https://arxiv.org/pdf/2612.14349v1#page=15).

```text
 4703 39948 16687 48865 89337 171359 177245 187496 264359
58827  9195 99687 40617 49755 144753 199135 194389 203642
63340  9132 99455 58774 67906 122166 190130 171985 217114
```

Its exact optimum is $q=87151/88293$, as reported in that appendix and checked by [enumeration](verify.py) of every allocation and every split of every pool. Select the second row, with $S=1000000$ and $b=9195$. Take $L=700000$, $H=2000000$ and $c_j=1$. We have $q(L+b)>L$ by integer multiplication, $qH>S$ and every old weight exceeds $1/q$.

The table gives one side of each partition by column numbers starting at one. The other side is its complement.

| Row | First side | Value | Complement value | $D_j$ |
| --- | --- | ---: | ---: | ---: |
| 1 | 1, 2, 3, 5, 6, 7 | 499279 | 500720 | 165906 |
| 2 | 1, 5, 7, 8 | 502106 | 497894 | 0 |
| 3 | 2, 4, 5, 7, 8 | 497927 | 502075 | 54293 |

Consequently $S-L+D_j\le465906<497894q$ for every row. The claim gives the identical optimum for all $n=3+k$ with $9+k=n+6$ goods. This lift permits repeated rankings among clones. It makes no assertion of distinct rankings or full row rank.
