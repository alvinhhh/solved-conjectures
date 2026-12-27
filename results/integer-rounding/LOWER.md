# A linear obstruction to integer voting weights

We compare integer weighted voting with the unit-margin linear relaxation in [Kawana and Matsui, §4](https://arxiv.org/pdf/2101.07621v2#page=12). A rational point has $q,w_i\ge1$, every winning sum at least $q$ and every losing sum at most $q-1$. The [rounding theorem](PROOF.md) gives a factor $n/4+O(\log n)$ simultaneously for all coordinates. We show the worst-case factor grows linearly even if the output may be any integral representation of the game.

For a rational unit-gap realization of a monotone weighted game, let $C$ be the minimum over all equivalent positive integral realizations of the maximum of the new-to-old ratios for the quota and the individual weights. For all sufficiently large $n$ there are $n$-player games with
$$
 C\ge n/8-O(\sqrt{n\log n}).
$$
A second construction gives the same lower bound on the ratio of the integer optimum to the LP optimum for each of three objectives, the quota, largest weight and total weight. The leading constant is open between $1/8$ and $1/4$.

In the first construction one designated player's ratio alone satisfies this bound in **every** integral representation. All input weights have polynomial magnitude, and no player is null. An elementary deterministic version already gives linear growth.

## Binary encoding with affine expected weight

For a power of two $L$, a pack has $\log_2 L$ players with coefficients $1,2,4,\ldots,L/2$. Make a group out of two packs and an extra player of coefficient $L$. For $0\le j\le L$, choose a uniform integer $b$ in $[0,L-1]$. Encode $(b+j)\bmod L$ in the first pack, $L-1-b$ in the second, and include the extra player when $b+j\ge L$. Denote the resulting random subset by $Z(j)$. Its coefficient sum is exactly $L-1+j$. Under **arbitrary** reassigned weights its expected weight is a constant plus $j$ times the reassigned weight of the extra player divided by $L$. Both packs have uniform marginal codes.

## The game

Take an even $N$, a power of two $m\ge2$, and a power of two $L$ large enough that $0\le a_i<m(L-2)/N$ for given nonnegative integers $a_1,\ldots,a_N$. Write $r=\log_2 m$, $h=N/2+2r$.

A player's weight will be a large integer multiple of a high part plus a nonnegative low part. High parts are written as tuples of four nonnegative integer digits. Use a common radix larger than every target digit and every possible coalition digit sum. Interpret tuples by ordinary base expansion in the order written.

* Make two blocks $X,X'$ with the same labels. Each has $N$ main labels $a_i$ and two separate correction packs with coefficients $1,2,4,\ldots,m/2$. For each correction label add another label zero, allowing a choice of one of the two. A label $a$ in $X$ has high digits $(0,1,0,a)$ and low part $a/m$. Its counterpart in $X'$ has high digits $(0,0,1,a)$ and low part zero.
* Add selectors $U,U'$ with respective high digits $(1,0,h,0)$ and $(1,h,0,0)$ and low part zero.
* Add a shared group $Y$ of the kind above. Its player of coefficient $b$ has high digits $(0,0,0,mb)$ and low part $b$.
* Add an ordinary group $Z$ of the same kind. Its players have high part zero and low part equal to their coefficient.

Let $H$ be the number with digits $(1,h,h,m(2L-1))$. Choose an integer multiplier $B$ just greater than the total of all low parts plus $3L+1$. The rational weight of each player is $B$ times its high part plus its low part. Set $q=BH+3L-1$ and declare coalitions winning at weight at least $q$.

All weights are at least one. A high part below $H$ loses by at least one and a high part above $H$ wins. At equality exactly one selector is present, and the count digits force only the corresponding block to be active. That block has $h$ labels whose sum is $m(2L-1-y)$, where $y$ is the selected coefficient sum in $Y$. Thus its low sum is integral in either case, even if the correction labels were chosen arbitrarily. This proves the unit gap on the **whole** cube.

## Boundary tests

Fix any $N/2$-subset $S$ of main indices. Choose one uniform residue $u$ in $0,\ldots,m-1$ and put $v=(-\sum_{i\in S}a_i-u)\bmod m$. Encode $u,v$ in the two correction packs, choosing the corresponding zero label for each unset bit. Each group below uses fresh uniform randomness conditional on its argument. Each residue is marginally uniform for every $S$. Put
$$
 k=(\sum_{i\in S}a_i+u+v)/m.
$$
Here $0\le k<L$. In either test use the selected labels in the active block only, and use the shared subset $Y(L-k)$ with coefficient sum $2L-1-k$. The following choices both have weight $q-1$.

1. Take $U$, block $X$ as selected, the shared subset and $Z(0)$.
2. Take $U'$, block $X'$ as selected, the shared subset and $Z(k)$.

Increasing the ordinary argument by one gives weight $q$ in each case. This verifies nontriviality. Every player occurs in some such exact-quota coalition, since $L-k>0$, the ordinary argument is then positive, and each marginal pack code is uniform. Thus everyone is pivotal somewhere.

## Constraints on any integral realization

Write $W_i,W'_i$ for the new integral weights on the main players and $Q$ for the new quota. Let $s,t$ be the new weights of the extra players of $Y,Z$ respectively, divided by $L$. In particular $t$ is the new-to-old ratio of the designated ordinary player.

The expected winning weight for a fixed test and $S$ exceeds the expected losing weight by exactly $t$. Consequently the expected losing weights all belong to $[Q-t,Q-1]$ and $t\ge1$. By the affine expectation formula, the two expected losing weights have the forms
$$
 A+\sum_{i\in S}(W_i-s a_i/m),\qquad
 A'+\sum_{i\in S}(W'_i-(s-t)a_i/m).
$$
Here $A,A'$ do not depend on $S$. This uses the fixed marginal means of all correction bits and of $u+v$. No symmetry or rounding assumption was imposed.

For any $N$ numbers $d_i$, the range of their half-subset sums equals the sum of the largest half minus the sum of the smallest half, hence $\sum_i|d_i-c|$ at any median $c$. Using integrality of the main weights gives
$$
 t-1\ \ge\ F(\beta):=\min_{c\in\mathbb R}\sum_i\operatorname{dist}(\beta a_i+c,\mathbb Z)
 \quad\text{for both }\ \beta=s/m,\ (s-t)/m. \tag{1}
$$
Subtracting the two tests also gives $2(t-1)\ge F(t/m)$.

## An elementary explicit family

Use $N=m$ a power of two, $L=2N$ and $a_i=i-1$, for $N\ge4$. If $t\ge N/8$ we are done. Otherwise put $d$ equal to a nearest integer to $N/(2t)$, so $1\le d\le N/2$ and $\operatorname{dist}(dt/N,\mathbb Z)\ge7/16$. For any shift $c$, the two distance summands for $i$ and $i+d$ in $F(t/N)$ add to at least $7/16$. Summing over $1\le i\le N-d$ counts each term at most twice. Thus $F(t/N)\ge7N/64$ and $t\ge 1+7N/128$ in this case. This proves linear growth directly.

## Near $n/8$

For any sufficiently large even $N$, take $m$ the least power of two at least $N^3$ and $L=4m$. Sample $a_i$ independently uniformly from $0,\ldots,Nm-1$. Put $K=\lfloor\sqrt N\rfloor$. Call a frequency $\beta$ good if $\operatorname{dist}(j\beta,\mathbb Z)\ge1/(3m)$ for every $1\le j\le K$.

Suppose $1\le t\le N$. At least one of the two frequencies in (1) is good. Otherwise each lies within strictly less than $1/(3m)$ of a rational with denominator at most $K$. Their difference $t/m$ lies between $1/m$ and $N/m$, ruling out equal rationals. Distinct such rationals differ by at least $1/K^2>(N+2/3)/m$, also impossible.

For every good frequency and every shift the expected distance is $1/4-O(N^{-1/2})$ or greater. Indeed the periodic triangle function $f(x)=\operatorname{dist}(x,\mathbb Z)$ has mean $1/4$ and Fourier coefficients $O(1/j^2)$ by integrating its two linear pieces. Its absolutely convergent Fourier series has tail $O(1/K)$. For $1\le j\le K$ the geometric sum gives
$$
 |\mathbb E e^{2\pi i j\beta a_i}|\le [2Nm\operatorname{dist}(j\beta,\mathbb Z)]^{-1}\le3/(2N).
$$
These estimates are uniform in the shift.

Modulo one there are at most $Lm$ candidate frequencies because $Ls,Lt$ are integral. Grid the shift modulo one at spacing $1/N$. Hoeffding's inequality for independent summands in $[0,1/2]$ and a union bound over at most $NLm$ choices give a sample with all good-frequency sums at least $N/4-O(\sqrt{N\log N})$. Moving off the shift grid costs at most one by Lipschitz continuity. Now (1) forces $t\ge N/4-O(\sqrt{N\log N})$. The case $t>N$ needs no estimate.

There are $2N+8r+4\log_2 L+4$ players. For prescribed large $n$ take the largest even $N$ fitting this count and pad by $O(\log n)$ additional ordinary weight-$L$ players. At the target high part all new low sums are still integral. Choose $B$ using the full padded set. The original tests remain valid with all padding absent, and each new player is interchangeable with the ordinary extra player. This proves the stated bound with no null players. All high digits, radix and multiplier can be chosen polynomially bounded.

## Closed-form labels with the same leading constant

One can dispense with the random sample at the cost of a larger lower-order term. Set $a_i=i^2$, let $m$ be the least power of two at least $16N^{5/3}$, $L=4m$, and $K=\lfloor N^{1/3}\rfloor$. The size condition on the labels holds and the same separation argument gives at least one good frequency, since $1/K^2>(N+2/3)/m$.

For $1\le j\le K$ put $\alpha=2j\beta$ with $\beta$ good. By pigeonholing the fractional parts of $0,\alpha,\ldots,4m\alpha$ and reducing the resulting fraction, choose coprime $b,q'$ with $1\le q'\le4m$ and $|q'\alpha-b|\le1/(4m)$. Goodness forces $2jq'>K$. Writing $e(x)=e^{2\pi i x}$, expanding the square by differences and summing the resulting geometric progressions gives
$$
 \left|\sum_{i=1}^N e(j\beta i^2)\right|^2
 \le N+2\sum_{h=1}^{N-1}\min\{N,1/(2\operatorname{dist}(h\alpha,\mathbb Z))\}
 \ll (N/q'+1)(N+q'\log(2q')).
$$
For the last inequality, on each block of at most $q'$ consecutive indices the residues $hb\bmod q'$ are distinct. The perturbation from $hb/q'$ to $h\alpha$ is at most $1/(4q')$, so the zero residue costs at most $N$ and all others together cost $O(q'\log(2q'))$ by the harmonic sum. Interpret a zero distance inside the minimum by the bound $N$.

Dividing the square root by $N$ gives $O(\sqrt{j/K}+N^{-1/6}\sqrt{\log N})$. Sum against the $O(j^{-2})$ Fourier coefficients and add the $O(1/K)$ tail. Uniformly in the shift, the mean distance is at least $1/4-O(N^{-1/6}\sqrt{\log N})$. Thus this explicit family gives $C\ge n/8-O(n^{5/6}\sqrt{\log n})$ by (1).

## Extension to the quota, maximum weight and sum of weights

The designated weight can be made to control all three objectives by adding $O(\sqrt{N})$ players. We compare each integer optimum to its own LP optimum.

Let $q_0,w^0$ be the unpadded realization of the section “Near $n/8$”, with $m\ge N^3$, $L=4m$ and labels from that argument, and $V=\sum_i w_i^0$. Call all players in $X$ and $X'$ marked, including correction and zero labels. Write $p=2N+8r$ for their number. The following three facts are useful.

* Every unmarked weight is integral. The ordinary group $Z$ is unmarked.
* Every preceding boundary test uses exactly $h$ marked players.
* Every marked player occurs in some exact-quota test.

Take $R=\lceil\sqrt N\rceil$ and $T=2^k L$ with $k$ the smallest positive integer giving $T\ge N(V+2L+1)$. Thus $k=O(\log N)$. Add a set of players called the chain, with the following low parts.

* Two copies of $2^j L$ for each $0\le j<k$.
* $R+1$ copies of $T$.
* $d=R+k+3$ copies of zero.

Let $M=2k+R+1+d$ be the chain size and $S_c=(R+1)T+2(T-L)$ its total low weight. Put
$$
 D=\lceil V\rceil+S_c+q_0+2L+1,\qquad J=h(M+1).
$$
Each chain player receives $D$ plus its low part. Each marked weight gains $(M+1)D$, while unmarked weights are unchanged. Add one switch of weight
$$
 (J-d)D+q_0-(T+L-1).
$$
Use quota $q_*=JD+q_0$. In particular the switch is positive.

To check the gap, count $M+1$ units per marked player, one per chain player and $J-d$ for the switch. Below $J$ units, even all positive low parts together cannot bridge the deficit. Above $J$ units even the negative low part of the switch cannot prevent winning. At $J$ without the switch, exactly $h$ marked players and no chain players occur, so the original gap applies. At $J$ with the switch, there are no marked players and exactly $d$ chain players. All remaining weights are integral and the low threshold for the chain plus unmarked players is $T+L-1$.

The old tests survive, so $t$ still satisfies (1). Write $G_b$ for the new integral weight of any chain player of low part $b$, distinguishing copies as necessary. For every zero-low chain player $z$ in the chain and each player of low part $2^j L$, $0\le j\le k$, we claim
$$
 G_{2^jL}-G_z\ge 2^j E,\qquad E=(L-1)t+1. \tag{2}
$$
Use the switch in both comparisons. Take a common chain subset of low sum $T-2^jL$ using one player at each level $j,\ldots,k-1$, avoiding the player under test. Complete the winner with the tested player and $j$ zero players. Complete the loser with $z$ and one player at each lower level $0,\ldots,j-1$. Both lists now contain $k+1$ chain players. Pad both identically to $d$ with unused zeros. Add $Z(0)$ to the winner and $Z(L-1)$ to the loser, with no other unmarked players. Their low totals are $T+L-1$ and $T+L-2$. Taking expectations, the ordinary difference costs $(L-1)t$, so the tested difference is at least $E$ plus the sum of the $j$ lower-level differences against the winner's zeros. Induction gives (2), including $j=k$.

Now use the switch, one common $T$ player and $Z(0)$. Complete a winner with $d-1$ zeros including any prescribed $z$. Form a loser by deleting $z$ and replacing $R$ of the remaining zeros by the other $R$ players of low part $T$. The loser has only $d-1$ chain players. By (2) the deleted zero player has weight at least $1+R2^k E$. Hence every chain player weighs at least
$$
 g=R2^k E\ \ge\ RT(1-1/L)t.
$$
For any marked player, take an old exact-quota test including it. Removing that player and adding the entire chain leaves $J-1$ units and loses. Its new weight is therefore at least $Mg$. The new integral quota is at least $hMg$ by an old losing test. The winner with the switch, one $T$ player, $d-1$ zero-low chain players and $Z(0)$ beats the coalition obtained by replacing the switch with $h-1$ marked players. The latter has $(h-1)(M+1)+d<J$ units. Thus the switch has weight at least $(h-1)Mg$ as well.

Every input weight occurs in a coalition of weight exactly $q_*$, and $q_*=JD+q_0\le(h+1)(M+1)D$. Counting the increments on the marked players, the chain and the switch gives input sum
$$
 V+p(M+1)D+MD+S_c+(J-d)D+q_0-(T+L-1)
 \le (p+h+1)(M+1)D,
$$
because $V+S_c+q_0<D$. The integral sum is at least $(p+h-1)Mg$. Thus the ratios for quota, maximum and sum, respectively, are at least
$$
 \frac{Mg}{(M+1)D}\cdot\frac{h}{h+1},\qquad
 \frac{Mg}{(M+1)D}\cdot\frac{h-1}{h+1},\qquad
 \frac{Mg}{(M+1)D}\cdot\frac{p+h-1}{p+h+1}.
$$
Since $D=(R+3+O(1/N))T$ and $M\ge R$, all three bounds are at least $(1-O(1/\sqrt N))t$. The player count is $2N+O(\sqrt N)$, proving the same $n/8-O(\sqrt{n\log n})$ lower bound. Each LP optimum is at most the objective value at this feasible point. For the maximum use a variable bounding all weights from above. The three LP optima need not have a common minimizer.

The switch and every chain player occur in exact-quota comparisons, and all original players retain their witnesses. If an exact player count is desired, start with an even $N=n/2-O(\sqrt n)$ leaving $O(\sqrt n)$ spare slots (for instance round down $n/2-5\sqrt n$ to even). Add that many further zero-low chain players and use the resulting $M,J$ throughout. This leaves every comparison and asymptotic estimate valid.

## Deterministic choice of the near-optimal labels

The probabilistic selection above can also be made deterministic in time polynomial in $N$. Let $\mathcal G$ be the finite grid of good frequencies and shifts above, and set $X_g(a)=1-2f(\beta a+c)\in[0,1]$ for $g=(\beta,c)$. For a uniform label the mean of each $X_g$ is at most $\mu=1/2+O(1/\sqrt N)$. Choose $\delta$ to be the largest power of two at most $\sqrt{\lceil\log_2 N\rceil/N}$ and use the potential
$$
 \Phi=\sum_{g\in\mathcal G}\prod_{i=1}^N(1+\delta X_g(a_i)).
$$
Initially $\mathbb E\Phi\le |\mathcal G|(1+\delta\mu)^N$. Choose successive labels to minimize the conditional expectation, evaluating the remaining factors by their exact means over the finite alphabet. Every step preserves the upper bound. All evaluations are polynomially many rational operations on numbers of polynomial bit length, since the frequency, shift, alphabet and dyadic denominators are polynomially bounded and common denominators can be used for the products. Concavity gives $\log(1+\delta x)\ge x\log(1+\delta)$ on $[0,1]$, hence for each $g$
$$
 \sum_i X_g(a_i)\le\frac{\log|\mathcal G|+N\log(1+\delta\mu)}{\log(1+\delta)}
 \le N/2+O(\sqrt{N\log N}).
$$
This yields the same lower bound on the distances.
