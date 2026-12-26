# Log-concavity of graded hook Specht dimensions

**Theorem.** For every integer $e\ge3$ and every hook $\lambda=(r+1,1^n)$, $r,n\ge0$, the coefficients of $\operatorname{grdim}_q S_e(\lambda)$ are positive throughout their support interval and log-concave. This proves the hook clause of [Hwang, Jang, Oh and Oh, Conjecture 2(2)](https://arxiv.org/pdf/2612.40405v1#page=3) in the sense of [Definition 2.9(2)](https://arxiv.org/pdf/2612.40405v1#page=14). The two-row clause and part (1) remain outside the claim.

[A prior partial solution](https://github.com/JuryBu/swarm_math/blob/7aaae220c85b49946b29ee9cc4f8b91fbbae6263/results/311_hwang_jang_oh_oh_hook_specht_graded_dim_log_concavity/README.md) treats every $t=\min(r,n)\le2$, a cubic lower bound on $\lfloor(r+n)/e\rfloor$ when $e\ge4$, and a larger explicit threshold when $e=3$. The theorem here removes all restrictions on the two lengths. In particular it covers balanced arms of arbitrarily large common length for every fixed $e\ge3$. The subset model is shared with the earlier work. The proof below instead compares conditional numbers of exchanges between adjacent sums.

## From tableaux to subsets

For nonnegative integers $a,b,c$, set
$$
 f_n(d)=[u^n q^d]\,(1+uq)^a(1+uq^{-1})^b(1+u)^c .
$$
This counts $n$-subsets of labelled items of weights $1,-1,0$ with respective populations $a,b,c$ and sum $d$. We prove that for
$$
 |a-b|\le1,\qquad c\ge\max(a,b),\qquad 0\le n\le a+b+c,
$$
the positive support is an integer interval and $f_n(d)^2\ge f_n(d-1)f_n(d+1)$ for every integer $d$.

To see the implication, put $L=r+n$, $a=\lfloor L/e\rfloor$, $b=\lfloor(L+1)/e\rfloor$, $c=L-a-b$. Then
$$
 \operatorname{grdim}_q S_e(\lambda)
 =q^{\lfloor r/e\rfloor+b-a}\sum_d f_n(d)q^d .
$$
Indeed, use the [tableau degree recursion (2.5)](https://arxiv.org/pdf/2612.40405v1#page=11) and [graded dimension formula (2.7)](https://arxiv.org/pdf/2612.40405v1#page=12) based on [Brundan, Kleshchev and Wang, Corollary 4.6](https://arxiv.org/pdf/0901.0218v3#page=17) and [Theorem 4.10](https://arxiv.org/pdf/0901.0218v3#page=18). After the corner, a tableau is any choice of $n$ leg steps among $L$ positions. The corner and each leg step contribute zero degree since the only node addable below has residue one less and none is removable below. An arm step at position $k=x+y$, ending with arm and leg lengths $x,y$, contributes
$$
 [e\mid x]+[k\equiv-1\pmod e]-[e\mid k].
$$
For $y>0$, compare the arm residue $x$ with lower addable residues $0,-y-1$ and lower removable residue $-y$. For $y=0$ only the lower addable residue $-1$ occurs and $x=k$. Summing the first term over $x=1,\dots,r$ and the last two over all positions except the leg steps gives the formula, including empty arms or legs. Writing $L=ae+\rho$, $0\le\rho<e$, gives $b=a+[\rho=e-1]$ and $c=(e-2)a+\rho-[\rho=e-1]\ge b$.

## Reduction to the fewest zeros

The sorted weights have successive gaps at most one. Move the first $n$ indices to the last $n$, one unit at a time, moving the rightmost first. The sums visit every integer between the extrema. This includes singleton supports.

For arbitrary populations and $h=\pm1$ we have
$$
 f_n(d)f_{n+1}(d)\ \ge\ f_n(d-h)f_{n+1}(d+h).                 \tag{1}
$$
Take $h=1$ and group pairs of subsets by their combined counts $P,M,Z$. Then $P-M=2d$, $P+M+Z=2n+1$, so $P,M$ have the same parity and $Z$ is odd. The count differences (second minus first) now determine both count triples. Their multiplicity is the product of three factors of the form
$$
 W_{a,P}(i)=\binom a{(P+i)/2}\binom a{(P-i)/2},
$$
with invalid entries zero, and similarly for $b,M$ and $c,Z$. The subsets may overlap. The left difference triples are $(v,v,1-2v)$ for $v\equiv P\bmod 2$, the right triples $(v+1,v-1,1-2v)$ for the opposite parity.

Each right factor list permutes its left counterpart. Indeed $v\pm1$ change parity bijectively and on either parity $|1-2v|$ visits every positive odd integer once. Each factor decreases weakly with absolute difference on its parity by binomial log-concavity. Ordering the left list by increasing $|v|$, positive first at ties, also orders $|1-2v|$ increasingly. Thus all three lists decrease together. This maximizes the sum of products because each nonnegative integer list is a sum of indicators of its positive upper level sets, and nested sets attain the largest possible intersection at each triple of levels. All lists have finite support. Exchanging signs gives $h=-1$.

Adding a zero replaces $f_n$ by $f_n+f_{n-1}$. In the log-concavity inequality for this sum the two cross terms follow from (1) at sizes $n-1,n$. Rows of invalid sizes are identically zero. Hence induction reduces us to $c=\max(a,b)$. For $c\le1$ all nonzero coefficients are one. Otherwise $c\ge2$ and
$$
 (A,B)=(c-a,c-b)\in\{(0,0),(1,0),(0,1)\}.
$$

## Adjacent sums

Fix $n$, write $f_d=f_n(d)$, and let $X=(p,m,z)$ be the counts in a uniform subset conditional on sum $d$. Thus $p-m=d$ and $p+m+z=n$. The numbers of swaps raising and lowering the sum by one are
$$
 R=(a-p)z+m(c-z),\qquad S=(b-m)z+p(c-z).
$$
Use subscripts for conditional means. Reversal of labelled swaps gives $f_d R_d=f_{d+1}S_{d+1}$. On an edge of the support both means are positive. Indeed $R=0$ forces $z=m=0$, or $z=c,p=a$, or $p=a,m=0$, each maximal in sum. It suffices to show $R_d\ge R_{d+1}$. Sign exchange then gives $S_d\le S_{d+1}$, so $f_{d+1}/f_d=R_d/S_{d+1}$ decreases weakly.

Couple $X$ with counts $Y$ at $d+1$ using a common uniform quantile of the minus count. At $d$ the latter has support
$$
 \left[\max(0,-d,\lceil(n-d-c)/2\rceil),
       \min(b,a-d,\lfloor(n-d)/2\rfloor)\right]\cap\mathbb Z .
$$
Both endpoints weakly decrease at $d+1$. On the overlap, the ratio of unnormalized masses at $d+1$ and $d$ for fixed $m$ is
$$
 \frac{\binom a{p+1}\binom b m\binom c{z-1}}
      {\binom a p\binom b m\binom c z}
 =\frac{a-p}{p+1}\frac z{c-z+1},
$$
decreasing in $m$. Hence the normalized mass difference (new minus old) has any positive terms before any negative ones, also for disjoint supports. Its prefix sums are nonnegative, so $m_Y\le m_X$. Exchanging signs and reversing the edge gives $p_Y\ge p_X$ at the same quantile, since $p=m+d$ at fixed $d$. The only moves and the corresponding gains $R(X)-R(Y)$, with $t=a-c+2z-n$, are
$$
\begin{array}{c|c}
 Y & R(X)-R(Y)\\ \hline
 (p+1,m,z-1) & c+t-1\\
 (p,m-1,z+1) & -t-1 .
\end{array}
$$

Both gains are nonnegative for $1-c\le t\le-1$. If $t\le-c$, complement both subsets and exchange signs. This sends $X$ to $(b-m,a-p,c-z)$, the populations to $(b,a,c)$, $n$ to $a+b+c-n$, $d$ to $d+b-a$, and $t$ to $-c-t$. It preserves $R$, interchanges the moves and bijects the conditional laws. Thus by integrality it suffices to treat $t\ge0$ for any coupling on the two moves.

## Bounding the second move

Fix a source triple $X$ with $t\ge0$ and put $s=c-z$. If $m=0$ or $s=0$, the second move is impossible and the gain is nonnegative. Otherwise its conditional probability $\pi$ satisfies
$$
 \pi\le\frac{f_d}{f_{d+1}}\frac{ms}{(b-m+1)(z+1)} .            \tag{2}
$$
Indeed the joint mass is at most the target triple's mass, and division by the source triple's mass gives (2) by binomial cancellation. The conditional mean gain is $c+t-1-(c+2t)\pi$. We bound (2) by $(c+t-1)/(c+2t)$.

If $d<B-1$, then $f_d\le f_{d+1}$. To see this, group matched signs with one zero each. Each triple contributes
$$
 1+(q+1+q^{-1})(u+u^2)+u^3 .
$$
With any remaining zeros each row is symmetric unimodal about zero. Products preserve this property by decomposing the coefficient sequences into nonnegative combinations of symmetric interval indicators, whose pairwise convolutions are symmetric unimodal. An unmatched sign adds a row centered at $-1$ or $1$. For an extra minus $d\le-2$, and otherwise $d\le-1$, so all summands weakly increase on the edge. Since $z=p+m+A+t$, we have $b-m+1\ge c-m\ge s$ and
$$
 \pi\le\frac m{z+1}\le1-\frac{t+1}{z+1}
 \le1-\frac{t+1}{c+2t},
$$
using $s\ge1$.

Now let $d\ge B-1$. Pointwise $S\le c^2$ and $S\le c(z+p)\le cn$. Every state at sum $d$ is a feasible shift $(p+j,m+j,z-2j)$ with rate
$$
 R(j)=(a-p-j)(z-2j)+(m+j)(s+2j),\qquad
 R(j)-R(0)=4j^2-(c+2t)j .
$$
It suffices to prove
$$
 R(j)(b-m+1)(z+1)(c+t-1)
 \ \ge\ c\min(c,n)\,ms(c+2t) .                              \tag{3}
$$
Indeed, average (3) over the conditional law at $d$, keeping the original $X$ fixed and varying only $j$. Use $f_d/f_{d+1}=S_{d+1}/R_d$ in (2). This gives $(c+2t)\pi\le c+t-1$.

## A direct proof of (3)

Put $K=\min(c,n)$ and $u=m-1+B$, so $0\le u\le m$. Since $z=p+m+A+t$, the assumptions give
$$
 z\ge m+u,\qquad a-p=m+s+t,\qquad b-m+1=c-u\ge m+s,\qquad
 n=2z-A-t\le2z-t .
$$
First,
$$
 K(c+2t)=K(c+t)+Kt\le(2z-t)(c+t)+ct
 =2z(c+t)-t^2\le2(z+1)(c+t-1),
$$
where $c=z+s$ and $s\ge1$. Thus it suffices to prove
$$
 R(j)(c-u)\ge2msc.                                      \tag{4}
$$
In particular $R(j)\ge 2ms+2mu$ suffices, since $c-u\ge s$.

If $j\ge m$, then the first product in $R(j)$ is nonnegative by feasibility and the second is at least $2m(s+2m)$. Otherwise integrality gives $j\le m-1\le u$, including all negative shifts. Now
$$
 R(j)\ge 2ms+s(u-j)+2mu-2uj+4j^2.
$$
In fact the difference is
$$
 (m+s-j)(z-m-u)+t(z-2j)+(m-u)(m-j)\ge0 .
$$
If $s\ge m$, use $s(u-j)\ge u(u-j)$ and
$4(u^2-3uj+4j^2)=(2u-3j)^2+7j^2$ to obtain $R(j)\ge2ms+2mu$.
If $s\le m$, then $mu-2uj+4j^2\ge(u-j)^2+3j^2$. Hence
$R(j)\ge2ms+mu$, enough for (4) because $c-u\ge m+s\ge2s$.
This proves (3) without enumeration.

Consequently $\mathbb E[R(X)-R(Y)\mid X]\ge0$ for each source triple. Averaging gives $R_d\ge R_{d+1}$. The ratio argument and the zero-weight reduction now give log-concavity throughout the claimed range. $\square$

## Verification scope

[HookShift](../../lean/HookShift.lean) proves inequality (3) for every feasible integer shift. [HookMean](../../lean/HookMean.lean) proves the two move gains, complement identity, middle interval bound, the increasing-edge estimate and the averaging step on the other edges for arbitrary finite probability weights, using the reversal identity and the target mass bound as hypotheses. It also derives a log-concavity inequality from the adjacent mean comparisons. The passage from graded tableaux to subsets, the rearrangement argument, construction of the coupling, and identification of these hypotheses for the subset distribution are written proofs.

Run `python3 -IBO verify.py` for independent finite checks including direct computation from the tableau recurrence.
