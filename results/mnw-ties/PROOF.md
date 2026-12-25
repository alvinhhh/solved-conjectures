# Choosing a fair maximum Nash welfare allocation

[Question and references](README.md) · [Lean arithmetic](../../lean/MnwTies.lean) · [Exact examples](verify.py)

## 1. Statement

There are $n\ge2$ agents and a finite set $M$ of $m$ goods. Valuations are normalized and submodular. Every marginal is $1$ or $k$ for a common real $k>1$. An allocation $X$ partitions all goods into labelled bundles. A maximum Nash welfare allocation (MNW) maximizes the number of positive values and then their product.

For a set $S$ and a positive integer $a$, write $\mu_i(S,a)$ for the largest possible minimum value to $i$ of the parts of an $a$-partition of $S$, allowing empty parts. Put $\mu_i=\mu_i(M,n)$. For $j\ne i$, compare $v_i(X_i)$ with

* $\mu_i(X_i\cup X_j,2)$ for pairwise maximin share (PMMS),
* $\mu_i$ for maximin share (MMS),
* $v_i(X_j\setminus\{g\})$ for every $g\in X_j$ for envy-freeness up to any good (EFX).

A factor $\alpha$ requires the first value to be at least $\alpha$ times the comparison value in every such test.

**Theorem.** Set $c=k-1$ and write $c=2j+f$ with $j$ an integer and $0\le f<2$. Define

$$
D=\begin{cases}
j & f=0,\\
j+1/(\lfloor1/f\rfloor+1) & 0<f<2.
\end{cases}
$$

Some **single MNW allocation** has all the following guarantees.

| Test | Guaranteed factor | Sharpness |
|---|---|---|
| PMMS | $k/(k+D)$ | Exact at every real $k>1$, attained on two agents |
| MMS | $1/2$, improved to $k/(2k-1)$ for integer $k$ | Exact uniformly and for each integer $k$ |
| EFX | $k/(2k-1)$ | Exact for every real $k>1$, even after choosing ties |

The PMMS factor for an integer $k$ is $2k/(3k-1)$. The best constants independent of $k$ are $2/3,1/2,1/2$ respectively. We do not determine the optimal MMS factor for a fixed noninteger $k$. Additional guarantees valid for every MNW allocation, such as those of [Lin and Zhou, Theorem 4.4](https://arxiv.org/pdf/2612.22455v1), continue to hold.

If $m<n$, all bundles in an MNW allocation have at most one good. The MMS is zero, the EFX test is immediate, and for a pair of singletons the smaller singleton value bounds the pair share. Henceforth $m\ge n$ and all MNW utilities are positive.

## 2. Rank, transfers and a product-preserving exchange

We recall the rank representation and the estimates behind Lin and Zhou's Lemmas 2.6, 4.1 and A.3, including how they apply at equality. For each agent,

$$
v_i(S)=|S|+c\,r_i(S).
$$

Indeed, the normalized submodular function $r_i(S)=(v_i(S)-|S|)/c$ has increments zero or one, hence is a matroid rank. A loop has singleton rank zero. The closure of a set consists of all goods whose addition does not increase its rank.

Fix $i$, and write

$$
t=r_i(X_i),\qquad s=|X_i|-t,\qquad v=kt+s,\qquad C=\operatorname{cl}_i(X_i).
$$

Give weight $k$ to goods outside $C$ and $1$ to goods inside. The resulting additive weight $w$ satisfies

$$
v_i(P)\le w(P)+ct,\qquad v_i(P)\le k|P|.
\tag{1}
$$

This uses $r_i(P)\le t+|P\setminus C|$. For a bundle $X_j$ of another agent let $u=v_j(X_j)$, let $x,y$ count its goods outside and inside, and put $w=w(X_j)=kx+y$ when the argument is clear. Write $p_g$ for the weight of $g$ and $q_g$ for its removal loss to $j$. The sum of removal losses is at most $u$ by diminishing returns. Comparing products after transferring $g$ gives

$$
p_g(u-q_g)\le vq_g.
\tag{2}
$$

When the donor becomes empty the left side is zero, so (2) still holds.

**Transfer estimate.** For every $g\in X_j$, $w-p_g\le v$. If some good of weight $k$ has loss $1$, (2) gives $k(|X_j|-1)\le v$. Otherwise each loss is at least the corresponding weight. If a loss is $1$, (2) gives $w\le u\le v+1$. If all losses are $k$, the bundle is independent for $j$ and $u=k|X_j|$. Apply (2) to a maximum-weight good to get the claim. Consequently

$$
y>0\ \Longrightarrow\ w\le v+1,\qquad
y=0\ \Longrightarrow\ w\le v+k.
\tag{3}
$$

Also $v_i(X_j\setminus\{g\})\le v+ct\le(2-1/k)v$, proving the EFX guarantee for every tie.

**Swap estimate.** If $s>0$ and $x>0$, trade any redundant good of $X_i$ for any outside good of $X_j$. Here redundant means deletion preserves rank. The remaining set has the same closure, so $i$ gains $c$. The outside good must have loss $k$ for $j$, since a loss of $1$ would give a strict product increase. Thus $(v+c)(u-c)\le vu$ and

$$
w\le\sum_{g\in X_j}q_g\le u\le v+c.
\tag{4}
$$

**Exchange.** Call $j$ rich for $i$ when $y=0$, $x=t+1$ and $s<k$. Suppose $t\ge1$. Fix a basis of $X_i$ and let $E$ be the remaining $s$ goods. Give $E$ to $j$ and any one good $z$ of $X_j$ to $i$. The new bundle of $i$ is independent of size $t+1$.

* In case I, $X_j$ is independent for $j$. The old product is $v\cdot k(t+1)$ and the new one is at least that, since $j$ keeps $t$ independent goods and gains $s$ goods. Hence equality holds. The utilities switch, ranks switch and excesses switch. Each good in $E$ is a loop for $j$. Indeed, it belongs to the closure of $X_j\setminus\{z\}$ for **every** $z\in X_j$. The intersection of these closures contains only loops. A nonloop outside the closure of $X_j$ is excluded throughout, and for one in the closure, deleting a member of its fundamental circuit other than itself excludes it.
* Otherwise some removal loss in $X_j$ equals $1$. By (4) this requires $s=0$. Then (2) gives $u\le t+1=|X_j|$, so $X_j$ consists of loops for $j$. In this case II the pair of utilities goes from $(kt,t+1)$ to $(k(t+1),t)$, again preserving the product.

In both cases every indicated choice gives another MNW allocation.

## 3. Selecting one tie

A bundle is **tangled** for its owner if deleting the owner's loops leaves a dependent set. An agent is **poor** if their value is below the MMS factor claimed in Section 1 times their MMS. Among all MNW allocations minimize the following tuple lexicographically.

1. Total rank of the bundles, each evaluated by its owner.
2. Sum of the squares of the excesses $s_i=|X_i|-r_i(X_i)$.
3. Number of tangled bundles with $s_i<k$.
4. Total number of goods that are loops for their owners.
5. Number of poor agents.

The minimum exists by finiteness. A case I exchange preserves the first two entries. Afterwards neither bundle is tangled. Thus if $i$ was tangled, the third entry drops. Otherwise the $s$ goods in $E$ were precisely the loops in $X_i$, so the third and fourth entries are unchanged.

## 4. The rounding constant

For each integer $r\ge1$ put $Q_r=\lfloor\lceil cr\rceil/2\rfloor$. It is the largest integer $q$ with $2q<cr+1$. Then

$$
D=\max_{r\ge1}Q_r/r,\qquad c/2\le D<k/2.
\tag{5}
$$

To see this, subtract $jr$ from $q$ and consider the residual inequality $2q'<fr+1$. For $f=0$ its largest solution is zero. For $1<f<2$ it implies $q'\le r$ with equality possible at $r=1$. When $0<f\le1$, set $a=\lfloor1/f\rfloor$. A positive $q'$ requires

$$
r\ge (2q'-1)a+1\ge (a+1)q'.
$$

Equality in the ratio is attained by $q'=1,r=a+1$, since $f(a+1)>1$. This proves the maximum formula. The ratios tend to $c/2$ and each is strictly below $(c+1)/2$. The maximum is attained, proving (5). In particular, integer $k$ gives $D=c/2$.

## 5. Sharp PMMS

Fix distinct $i,j$ in the selected allocation. Suppose a split of their union gives both parts value to $i$ strictly above $(1+D/k)v$. For each part $P$ define

$$
z=|P\setminus C|,\qquad e=|P|-t-s,\qquad h=t-2z,\qquad B=2e-ch.
$$

The rank bounds (1) and the assumed violation give

$$
e>Dt-cz+Ds/k=Dh+(2D-c)z+Ds/k,\qquad
ke>Dt+Ds/k-cs .
\tag{6}
$$

Consequently $B>2Ds/k$ by $2D\ge c$. Adding over the parts gives

$$
B_1+B_2=2(w-v)>0.
\tag{7}
$$

**When $y=0$.** We have $x\ge1$. If $s\ge k$, then (4) gives $B_1+B_2\le2c$ while the strict lower bounds give $B_1+B_2>4Ds/k\ge2c$. Hence $s<k$. If $s=0$, (3) gives $x\le t+1$. If $s>0$, (4) gives $kx\le kt+s+c<k(t+2)$, with the same conclusion. Positivity in (7) now forces $x=t+1$. Thus $j$ is rich for $i$.

For $s=0$, one part has at most $t$ goods, and for $t=0$ one part misses the sole outside good. Either way a part has value at most $v$. Hence $t,s\ge1$. If $X_i$ is untangled there are at most $2t+1$ nonloops for $i$ in the union. The two values sum to at most

$$
2kt+k+s\ \le\ (3-1/k)v\ \le\ 2(1+D/k)v .
$$

The first comparison has difference $(k-1)(t-1)-1+s(2-1/k)\ge0$. This is impossible, so $X_i$ is tangled. The case I exchange then lowers the third entry of the tuple, a contradiction.

**When $y>0$, the transfer bound must be tight.** If $h>0$, (6) gives $e>Dh$, hence $B\ge1$ by (5). If $h=0$ then $e$ is a positive integer, so $B\ge2$. If $h<0$ and $B\le1$, use $cs\le2Ds<k$ and (6) to get $ke>-k$, hence $e\ge0$. Now $B\le1$ forces $e=0$, and (6) gives $s>0$. In this case $B\ge c$.

Suppose one slack is below $1$. Then $c<1$, $s>0$ and $x>0$ since that part has $h<0$. Both slacks are at least $c$. By (4) and (7) their sum is at most $2c$, so both equal $c$. Both therefore have $e=0$, $h=-1$. This forces $x=t+1$ and $y=s-1$. But $cs\le2Ds<kc$ implies $s<k<2$, so $s=1$ and $y=0$, a contradiction.

Thus (3) and (7) give

$$
B_1=B_2=1,\qquad w=v+1.
\tag{8}
$$

If $k\ge2$ then $cs<k$ gives $s\le1$. If $k<2$ and $x>0$ then $s=0$ by (4).

**Using equality.** All outside goods have loss $k$ for $j$. This follows from (4) when $s>0$. When $s=0$, an outside loss $1$ would give $u\le t+1$ by (2), so there would be at most $2t+1$ goods and a part worth at most $v$. Also $x\le t$, since $y=k(t-x)+s+1\ge1$ and when $x>0$ we have $s<k$.

If all inside goods have loss $k$, then $X_j$ is independent. If $x>0$ and $s=0$, (2) applied outside gives $|X_j|\le t+1$, again impossible. If $x>0$ and $s>0$, then $s=1$ and $u\le v+c=k(t+1)$ by (4), whereas $x+y=t+2+c(t-x)\ge t+2$. Thus $x=0$. Now $u=k(v+1)$, and transferring one inside good changes the utilities to $(v+1,kv)$, preserving the product and lowering total rank.

Otherwise an inside loss $1$ gives

$$
u\le v+1=w\le\sum_{g\in X_j}q_g\le u.
$$

Equality implies rank $x$ for $j$, and all $x$ outside goods are indispensable to that rank. Every basis must therefore consist of exactly these goods, so the inside goods are loops for $j$. Moving any such good swaps utilities and preserves total rank. The change in the squared-excess sum is $2(s+1-y)=-2k(t-x)$. Minimality forces $x=t$, hence $y=s+1$.

If $t=0$, all $2s+1$ goods are loops for $i$ and one part is worth at most $s$. If $s=0$, one part has size at most $t$. The only remaining case is $k\ge2$, $s=1$, $t\ge1$.

**The five-good case.** Now $h_1+h_2=0$, and neither is zero since $2e=1$ is impossible. The negative $h$ has $e=0$ and $-ch=1$, forcing $k=2$. Equation (6) gives $0>t/2+1/4-1$, so $t=1$. Both parts must be worth at least $4$, as values are integral and the threshold is $15/4$.

Transfer an inside good to $i$. If $X_i$ was tangled, the third entry drops because $s_i$ becomes $2=k$ while $j$ remains untangled. Otherwise $X_i$ has one nonloop. If both inside goods of $X_j$ were loops for $i$, the total of the two values would be at most $5+2=7$. So choose an inside good that is a nonloop for $i$. The third entry is unchanged and the fourth drops. This final contradiction proves PMMS.

## 6. The simultaneous MMS guarantee

We first show that a poor $i$ has $t\ge1$ and a rich partner. Our upper bound on $\mu_i$ is obtained by finding a light part in a partition realizing it. Additive weights have the same total on that partition and on $X$.

* If $s\ge k$, (3) and (4) bound all bundle weights by $v+\max(1,c)$, including $w(X_i)=t+s\le v$. Thus $\mu_i\le v+\max(1,c)+ct\le2v$, using $v-ct=t+s$. For integer $k$, the maximum is $c$ and $c\le cs/k$, giving $\mu_i\le (2-1/k)v$.
* If $s<k$ and there is no rich partner, each other bundle has weight at most $v+1$. Indeed, for $y=0$ the argument in Section 5 gives $x\le t+1$, and equality would be rich. The average weight is strictly below $v+1$. Thus $\mu_i<v+1+ct\le2v$, using $t+s\ge1$. For integer $k$ some part has weight at most $v$, giving $\mu_i\le v+ct\le(2-1/k)v$.
* If $s<k$, $t=0$ and a rich partner exists, give outside goods weight $\min(k,s+1)$ and inside goods weight $1$. Nonrich bundles still weigh at most $s+1$, rich ones are singletons and $X_i$ weighs $s$. A part weighs strictly less than $s+1$. If $k\ge s+1$ it contains only loops and is worth at most $s$. Otherwise the weight bounds value since $t=0$, so it is worth less than $s+1\le2s$, and at most $s$ for integral $k$.

Now take a poor $i$ and a rich $j$. **Case II cannot occur.** After such an exchange $j$ would have value $t$, and (3) relative to $j$, or the transfer estimate with one good omitted, implies that every other bundle has size at most $t+1$. Indeed all weights are at least $1$. Thus $m<n(t+1)$ and $\mu_i\le kt=v$, a contradiction.

In case I, agent $i$ now gets $k(t+1)$. Before the exchange all bundle weights for $i$ were at most $\max(v+1,k(t+1))<k(t+1)+1$. Consequently $\mu_i<ct+k(t+1)+1\le2k(t+1)$. For integer $k$, $s\le k-1$ gives $\mu_i\le ct+k(t+1)\le(2k-1)(t+1)$. So $i$ is no longer poor.

**Protecting the donor.** Agent $j$ now gets $v=kt+s$. Define the additive weight

$$
F(P)=|P|+c\,|\{g\in P:r_j(\{g\})=1\}|.
$$

It dominates $v_j(P)$. We claim that after the exchange every bundle has weight at most $v+k$. Agent $i$ has only $t+1$ goods and $j$ has weight exactly $v$.

Consider a third bundle $X_\ell$, unchanged under all choices of the donated $z\in X_j$. For each nonloop $g$ of $j$ in this bundle, there is a choice of $z$ putting $g$ outside the closure of the new bundle of $j$, by the intersection property in Section 2. Since that exchange also gives an MNW allocation, transferring $g$ to $j$ yields, with $u_\ell=v_\ell(X_\ell)$ and loss $q_g$ to $\ell$,

$$
(v+k)(u_\ell-q_g)\le vu_\ell,\qquad u_\ell\le(t+1+s/k)q_g .
$$

The choice of $z$ may vary with $g$.

* If one such loss is $1$, then $|X_\ell|\le u_\ell<t+2$, so $F(X_\ell)\le k(t+1)$.
* If there are such nonloops and all have loss $k$, then $F(X_\ell)\le\sum_{g\in X_\ell}q_g\le u_\ell\le v+k$.
* If the bundle consists of loops for $j$, then $F(X_\ell)=|X_\ell|\le v+1$ by (3).

This proves the claim. The average is strictly below $v+k$ since $j$ has weight $v$. Thus $\mu_j<v+k\le2v$, and for integer $k$ we have $\mu_j\le v+k-1\le(2-1/k)v$ since $v\ge k$. Neither participant is poor after the exchange, so the fifth entry drops while the first four are lexicographically nonincreasing. This contradicts our selection and proves simultaneity.

For integer $k$, given an MNW allocation, this selection can also be implemented by local improvement. Test single-good transfers and case I exchanges, taking one arbitrary basis and one donated good for each eligible ordered pair. Accept a move only if it preserves MNW and decreases the tuple. The proof ensures that if either target fails some tested move works. The tuple consists of integers bounded respectively by $m,m^2,n,m,n$. Rank, closure and loop tests use value queries, and [Lin and Zhou, Theorem 5.5](https://arxiv.org/pdf/2612.22455v1) supplies the integer-$k$ MMS computation. This gives a polynomial number of steps from the given optimum. The existence proof for general real $k$ does not require a computational model for arbitrary reals.

## 7. Why even the best tie cannot do better

Adapt Lin and Zhou's Example 4.3 by choosing the rival size to make transfers strictly unprofitable. For an integer $t\ge1$, put $b=\lceil kt\rceil$, take $m=t+(n-1)b$ and set

$$
v_1(S)=|S|+c\min(t,|S|),\qquad v_\ell(S)=|S|\quad(\ell>1).
$$

Every MNW allocation has sizes $(t,b,\ldots,b)$. From these sizes, moving a good to agent 1 changes the two-factor product by $b-kt-1<0$. Moving one the other way changes it by $k(t-b-1)<0$. A transfer between two other agents decreases their product by $1$. To see why this suffices globally, the log of each positive utility has nonincreasing successive gains with size. Reach any other positive size vector by transfers only from net donors to net recipients. Every such transfer decreases the log sum at least as much as its first possible use from the displayed vector. An empty bundle cannot be optimal.

For $n=2$ the best split for agent 1 balances sizes, so the pair share is

$$
ct+\lfloor(t+b)/2\rfloor=kt+Q_t .
$$

Choosing $t$ attaining (5) proves sharpness of the PMMS factor. For example $k=7/2$ and $t=3$ give $14$ goods, value $21/2$, share $29/2$ and ratio $21/29$.

Removing one good from a rival leaves value $ct+b-1$ to agent 1. For $n\ge\max(2,b-t)$ the MMS is also $ct+b-1$, since $\lfloor m/n\rfloor=b-1\ge t$. Both ratios tend to $k/(2k-1)$ as $t$ grows. Finally let integer $k$ tend to infinity to get all three uniform upper bounds. These obstructions hold for every tie.
