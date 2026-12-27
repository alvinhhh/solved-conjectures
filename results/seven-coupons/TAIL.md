# Seven coupons, one comparison law for every horizon from 100 on

**Theorem.** In both seven-coupon models of [Zderzhikov and Shabanov §8](https://arxiv.org/pdf/2611.38970v1#page=38), for every input law there is a **single** law from the proposed family whose probability of completing collection is at least the input's at every integer $k\ge100$. The same comparison is strict throughout this range unless the input already belongs to the family up to relabeling.

The proof uses the [all-horizon two-pair lemma](PAIRS.md). The individual maximizers and asymptotic optimal failure probability are derived below. Exact rational bounds for the finite scalar estimates appear in [tail.py](tail.py).

## Proof

Put $K=100$. Write $b=3,4$ for the size of the omitted set, $R=b/7$, $p_i,q_{ij}$ for the one-draw single and joint omission probabilities. The **selected triple** is the omitted set if $b=3$, its complement if $b=4$. Write $F_k$ for input failure. Use the following constants, with $C=R+e,\ T=R-f$.

| $b$ | $e$ | $f$ |
|---|---|---|
| 3 | .0070 | .0131 |
| 4 | .0093 | .0175 |

For later use, a general overlap estimate applies to any grouping of the coupons into five groups. Let $N$ count the groups containing an always omitted coupon. Then
$$
 F_k=\mathbb EN-\mathbb E(N-1)_+ .
$$
Suppose a replacement law differs by at most $\Delta$ in the sum of absolute differences of one-draw masses and that each of $m$ cross-group coupon pairs has joint omission probability at most $D$ under both laws. Replacing the $k$ draws one at a time changes the last expectation by at most $4km\Delta D^{k-1}$. The integrand is at most four and vanishes unless the other $k-1$ draws already omit a common cross-group pair. Even with a mixture of original and new positions this has probability at most $mD^{k-1}$.

Fix $k\ge K$ in the comparisons below. No step choosing the output depends on $k$.

If $\max p_i>C$, use the balanced family member, with all $p_i=R$. Its failure probability is at most $5R^k$ by the union bound on five distinct indicators. The input has $F_k\ge(\max p_i)^k>5R^k$, since $(C/R)^K>5$. Otherwise every $p_i$ is in $[R-6e,C]$, since the seven average to $R$.

### A path on three coupons

Join $i,j$ when $q_{ij}\ge T$. If there is a path of length two, call its vertices $A$ and let $B$ be the other four. Let $M$ be a single omitted set. Put $w=\Pr(A\subseteq M)$, $u=\mathbb E|A\cap M|/3$, $s=\Pr(0<|A\cap M|<3)$. Then $u-w\ge s/3$, $u\le C$, and
$$
 w+s=\Pr(\text{at least one of }A\text{ omitted})\le3C-2T.
$$
Indeed, for a path $i,j,l$, inclusion-exclusion subtracts $q_{ij},q_{jl}$ and the remaining two terms sum to a nonpositive quantity. Also $w\ge W=2T-C$ by intersecting the two events of joint omission along the path.

Project to a law with no split of $A$, preserving $u$ and every $p_j$ for $j\in B$. For $b=3$, put probability $u$ on the omitted set $A$, and $1-u-p_j$ on $B\setminus\{j\}$. For $b=4$, put probability $1-u$ on the omitted set $B$, and $p_j-(1-u)$ on $A\cup\{j\}$. These weights sum to one by the marginal sum and are strictly positive since $2C<1$ in the first case and $4-6C>1-W$ in the second.

The sum of absolute differences of the two laws is at most $6s$. The removed split weights sum to $s$, and each nonsplit atom changes by at most $s$. For the exceptional atom this follows from $0\le u-w\le s$. For each of the four others, when $b=3$ the old mass is $1-w-s-p_j+\Pr(\mathrm{split},j\in M)$, so the difference is $s-(u-w)-\Pr(\mathrm{split},j\in M)$. For $b=4$ the old mass is $p_j-(1-w-s)-\Pr(\mathrm{split},j\in M)$, giving the same absolute bound.

Group the three coupons in $A$ together and keep four singleton groups. An upper bound on all 18 cross-group joint omission probabilities, for either law, is
$$
 \rho=\begin{cases}
 \max(3C-1+2(C-T),\,2(C-T))&b=3,\\
 \max(1-W,\,2C-1+2(C-T))&b=4.
 \end{cases}
$$
For $b=3$ a pair in $B$ has joint rate at most $2C-1+w+s$, because every nonsplit $B$ triple hits it. An $A,B$ pair has rate at most $C-w$. For $b=4$ a pair in $B$ has rate at most $1-w$, because omitting all $A$ leaves room for only one $B$. An $A,B$ pair has rate at most $C-(1-w-s)$ since omitting all $B$ precludes any $A$. Substitute $w=u,s=0$ for the projected law.

The singleton contributions to $\mathbb EN$ are unchanged. If $X$ counts always omitted coupons in $A$, then $\mathbf{1}_{X>0}\ge(X-\mathbf{1}_{X=3})/2$. Thus the decrease in $\mathbb EN$ is at least
$$
 (3u^k-w^k)/2-u^k\ge ksW^{k-1}/6.
$$
The overlap estimate costs at most $432ks\rho^{k-1}$, strictly less when $s>0$ because $6\cdot432(\rho/W)^{99}<1$. The resulting nonsplit law is improved by uniform averaging of the four $B$ weights, as proved below.

### At most one joined pair

Suppose no such path exists. The graph is a matching of size at most two, since each joined pair belongs to the selected triple with probability at least $T$ or $1-2C+T$, respectively, both greater than $1/3$. If it has at most one edge, keep that pair (or make any pair), leaving five singletons. Select the larger omission marginal in the pair and each singleton. Bonferroni and Hölder with group sizes $2,1,1,1,1,1$ give
$$
 F_k\ge R^k\,7\left(\frac{7}{2\cdot2^{1/(k-1)}+5}\right)^{k-1}-15T^k>5R^k.
$$
The positive factor exceeds 5.7 at $k=100$ and is nondecreasing because $((2\cdot2^{1/t}+5)/7)^t$ is a weighted power mean of order $1/t$ with $t=k-1$ and $15(T/R)^K<.7$. Use the balanced law.

### Projecting the two joined pairs

Call the pairs $P,Q$, and the set of singles $J$. A split of a pair means that exactly one member is selected. Set
$$
 S=\sum_{D=P,Q}\Pr(D\text{ split})\le4(C-T)=4(e+f).
$$
Let $r_P,r_Q$ be the average *selection* marginals within the respective pairs, and $r_j$ the individual selection marginals of $j\in J$. We project to a law in which neither pair ever splits, retaining those five numbers.

For the input put $a_j=\Pr(P+j), b_j=\Pr(Q+j), z=\Pr(J)$, where the notation denotes the entire selected triple. These outcomes are precisely the nonsplit triples. The desired new mass on $J$ is $z'=1-r_P-r_Q$. We have
$$
 |z'-1/7|\le2e,\qquad |z-z'|\le S/2.
$$
Indeed $2(r_P+r_Q)+\sum_{j\in J}r_j=3$. For $b=3$, each selection marginal is at most $3/7+e$, so $r_P+r_Q$ lies between $6/7-3e/2$ and $6/7+2e$. For $b=4$ each is at least $3/7-e$, giving the reversed deviations. For the second estimate, the random variable one minus half the number of selected paired coupons equals the indicator of $J$ off split draws, and has modulus at most $1/2$ on split draws. Its expectation is $z'$.

We need a nonnegative two-row table $a'_j,b'_j$ with column sums $r_j-z'$ and row sums $r_P,r_Q$. The columns are positive since $r_j\ge3/7-6e$. Their total equals $r_P+r_Q$. Each differs from the original column by at most $2S$, allowing for the split probability and the change in $z$. First adjust each column by adding or removing nonnegative entries at total absolute cost at most $6S$. The first row sum then differs from its target by at most $7S$, since originally it differed by at most $S$. Transfer within columns from the surplus row to the deficient one at absolute cost at most $14S$. Including the change to $z$ and the removal of split outcomes, the sum of absolute differences of the two laws is at most $22S$.

### Comparing the unions

Group together the two members of each pair, leaving the singles as three separate groups. Every joint omission probability across distinct groups, for either law, is at most
$$
 H=(b-1)/7+3e+2(e+f).
$$
For a paired coupon and a singleton the rate is at most $C-z$ (or $C-z'$): the triple $J$ selects exactly one of the two, hence omits exactly one. For different pairs, the rate is at most $S$ when $b=3$, or $1/7+2e+S$ when $b=4$, by bounding the joint selection rate by $S$. For two singles it is at most $z+S$ when $b=3$ or $1/7+2e+z+S$ when $b=4$. For the paired coupon and singleton use $z\ge1/7-2e-S/2$. For the remaining bounds substitute $z\le1/7+2e+S/2$, $S\le4(e+f)$ to get the stated bound. The projected law obeys the same estimates with $z'$ and zero split probability.

Let $N$ count groups having an always omitted coupon. Projecting decreases $\mathbb EN$ by at least $kST^{k-1}/2$. For pair $i,j$ the decrease is
$$
 p_i^k+p_j^k-q_{ij}^k-\left((p_i+p_j)/2\right)^k
 \ge \tfrac{k}{2}(p_i+p_j-2q_{ij})T^{k-1},
$$
by Jensen and $p_i,p_j\ge q_{ij}\ge T$. The singles are unchanged.

By the overlap estimate with 19 cross-group pairs the cost is at most $4k\cdot19\cdot22S H^{k-1}=1672kSH^{k-1}$. This is strictly smaller than the gain if $S>0$ since $2\cdot1672(H/T)^{99}<1$ in both cases. If $S=0$, the input is already paired. Apply [PAIRS.md](PAIRS.md) to the paired law, giving a single canonical law of selected triple-block mass $(r_P+r_Q)/2$ and strict improvement at every horizon considered. This proves the theorem subject to the smoothing argument below. $\square$

## Individual extrema

**Theorem.** In both seven-coupon models of Zderzhikov and Shabanov, §8, for each integer $k\ge100$ the entire set of maximizers of the completion probability consists, up to relabeling, of one law from their proposed family. Write $A\sqcup B=[7]$, $|A|=3$. The selected triple is $A$ with probability $h$ and each of the four triples inside $B$ with probability $(1-h)/4$. With $t=k-1$, the parameter is as follows.

* For selected triples **omitted** ($b=3$), set $a_k=4(3/4)^k-6(1/2)^k+4(1/4)^k$. Then $h/(1-h)=a_k^{1/t}$.
* For selected triples **drawn** ($b=4$), $x=h/(1-h)$ is the unique positive root of $3[(x+1/4)^t-x^t]=1-4^{-t}$.

**Optimizing the nonsplit law.** Conditional on a selected triple inside $B$, label it by its omitted member of $B$. For omitted triples the conditional success criterion, when every draw selected a $B$ triple, is to see all four labels. With both parts sampled success is certain. Averaging any two label weights strictly improves the all-four probability if the pair is unequal and all four label weights are positive, by conditioning on the other labels and using $1-z^m-(1-z)^m$ for seeing both among $m\ge2$ remaining draws. The projected weights on the path branch are strictly positive. If a label has zero weight at positive total, the all-label probability is zero and uniform averaging still improves strictly. For drawn triples success requires at least one $A$ and at least two different $B$ labels. For $0<h<1$, uniform weights uniquely maximize this probability by strict convexity of the power sum for at least two $B$ draws.

The two resulting failure functions are
$$
 h^k+a_k(1-h)^k,\qquad
 (1-h)^k+4(h+(1-h)/4)^k-3h^k-4((1-h)/4)^k .
$$
The first is strictly convex. Dividing the first derivative of the second function by $k(1-h)^t$ gives $3[(x+1/4)^t-x^t]-(1-4^{-t})$, strictly increasing in $x$ from a negative value to infinity. This proves both formulas and uniqueness.

The simultaneous comparison proves that no other laws can maximize these probabilities. In particular the optimal failure probability is $(7/3^{3/7}+o(1))(b/7)^k$. To see this, set $u=h$ if $b=3$, $u=1-h$ if $b=4$, and $v=(b-3u)/4$. The union bound $u^k+4v^k$ at $u=R(1+4\log(3)/(7k))$ gives at most $R^k\,7/3^{3/7}$ by $1+x\le e^x$. Optimal $u,v$ both converge to $R$ since $\max(u,v)^k\le5R^k$. The formulas above show that all terms besides $u^k+4v^k$ are then $o(R^k)$. Hölder gives $u^k+4v^k\ge R^k\,7(7/(3\cdot3^{1/t}+4))^t$, with the required limiting coefficient. $\square$
