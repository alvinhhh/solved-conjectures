# The smallest hypergeometric tail at the mean

**Scope.** We prove the finite two-valued case directly. [Premkrishna, Theorem 1.2](https://github.com/ShrishPremkrishna/ahlswede-khachatrian-large-k/blob/07e37b25e39eb4a72011a015e19e1dc749c1d6ef/paper/ak.tex#L73-L114), reports the intermediate table below for unrestricted lists once the sample size is sufficiently large. See [the comparison and earlier conjectures](REFERENCES.md#the-sufficiently-large-sample-theorem). No large-sample cutoff or unrestricted theorem is assumed in this argument.

## Statement

Fix integers $1\le k<n$. Draw a uniform $k$-subset of an $n$-set and write $X_i$ for the size of its intersection with a prescribed $i$-set. Put
$$
 U_i=\Pr(X_i\ge ik/n),\quad L_i=\Pr(X_i\le ik/n),\qquad
 M(n,k)=\min_{1\le i<n}U_i.
$$
Both inequalities include equality. The question of [Ai and Pelekis](https://arxiv.org/pdf/2601.09485v2#page=1), also posed explicitly by [Ai, Kuželka and Pelekis, p. 3](https://arxiv.org/pdf/2606.30486#page=3), asks for a sharp lower bound and an optimizing number of marked elements. The table below gives both for every pair. In the retention problem of Ai and Pelekis the optimal probability of exceeding the expected amount retained is $1-M(n,k)$. Permitting $i=n$ does not change the minimum.

**Theorem.** One has $M(n,k)=M(n,n-k)$. After replacing $k$ by $\min(k,n-k)$, put $p=k/n$. The entries in the second column are to be evaluated with this reduced sample size.

| Sampling fraction | Minimum |
|---|---|
| $0<p\le 1/4$ | $U_1=p$ |
| $1/4<p<1/3$ | $\min(U_1,L_3)$ |
| $p=1/3$ | $U_1=p$ |
| $1/3<p<2/5$ | $\min(U_3,L_5)$ |
| $p=2/5$ | $U_3$ |
| $2/5<p<1/2$ | $\min(L_2,U_5)$ |
| $p=1/2$ | $U_1=p$ |

Read $U_i$ as the choice $i$ and $L_i$ as the choice $n-i$. If the sample size was complemented, complement the resulting choice once more. See [all optimizers](OPTIMIZERS.md) for the complete rule, including additional ties. For $k=n$ the tail is identically one.

Write $(x)_s=x(x-1)\cdots(x-s+1)$, with $(x)_0=1$. In the rows where they are used, the entries have the forms
$$
 L_3=\frac{(n-k)_3}{(n)_3},\quad
 U_3=\frac{(k)_3+3(k)_2(n-k)}{(n)_3},\quad
 L_2=\frac{(n-k)_2}{(n)_2},
$$
$$
 L_5=\frac{(n-k)_5+5k(n-k)_4}{(n)_5},\qquad
 U_5=\frac{(k)_5+5(k)_4(n-k)+10(k)_3(n-k)_2}{(n)_5}.
$$
In particular the optimization involves at most two expressions of degree at most five.

## Proof

Complementing the marked set gives $U_{n-i}=L_i$. Complementing the sample exchanges the two tails as well. We may therefore take $p\le1/2$ and compare both tails for $1\le i\le n/2$. The displayed expressions follow by counting sample membership on the marked set.

**Known range and division points.** The [partition argument on Math Stack Exchange](https://math.stackexchange.com/a/5055384) applies at the division points. When $n=rk$, partition uniformly into $r$ groups of size $k$. At least one group meets the marked set in at least $i/r$ points, so $U_i\ge1/r$. This proves the rows for $1/3$ and $1/2$.

At $n\ge4k$ the bound is [Kim, Kim and Kim, Theorem 1](https://www.sciencedirect.com/science/article/abs/pii/S0167715226004281). For completeness, the known range $p\le1/4$ follows from the discrete increasing failure rate inequality of [Ai, Karagiannis, Kuželka and Pelekis, Theorem 2](https://arxiv.org/pdf/2610.24726#page=4). We give the reduction so that no general nonnegative subset sum theorem is needed. Here allow all $1\le i<n$. If $ip\le1$, inclusion of a single designated marked element suffices. If $i=n-1$ the upper tail is $1-p$. Otherwise put $m=\lceil ip\rceil-1$, $b=n-i-k+m$. Then $m\ge1$ and $b=n-i-1-\lfloor(n-i)p\rfloor\ge1$. Both $m,m+1$ are in the support. The ratio of the masses at $m+1,m$ is at least $1/2$, since
$$
 2(i-m)(k-m)-(m+1)(b+1)
 =(m-1)(b-1)+2(ik-nm-1)\ge0.
$$
The mass ratios are decreasing, hence the survival probabilities are log-concave. Indeed, the survival probability divided by the mass is a sum of successive products of the ratios and decreases along the support. The cited theorem with $\gamma=1/2$ gives $U_i\ge1/4$.

**Bounding the proposed minimum.** It remains to consider $1/4<p<1/2$, excluding $1/3$. Direct counts in [verify.py](verify.py) handle $n<60$. Assume $n\ge60$. Let $B$ denote the proposed value. In the three consecutive ranges cut by $1/3,2/5$ we have respectively
$$
 B\le\min\{p,(1-p)^3\},\qquad B\le p^2(3-2p),\qquad B\le (1-p)^2.
$$
Use the middle bound at $2/5$. The no-hit bounds follow by multiplying conditional probabilities. For the middle bound the difference between its right side and $U_3$ is
$$
 \frac{k(n-k)(n-2k)(3n-2)}{n^3(n-1)(n-2)}\ge0.
$$
In particular $B\le9/25$ everywhere. The following finer rational bounds $B\le c$ follow by monotonicity of the displayed functions. In the fourth row split at $p=8/25$. At a shared endpoint still under consideration, either adjacent bound is valid. The exceptional values $1/3$ and $1/2$ have already been settled separately.

| Left | Right | $c$ | Tails omitted from the check |
|---|---|---|---|
| 1/4 | 13/50 | 13/50 | $U_1,L_3$ |
| 13/50 | 11/40 | 11/40 | $U_1,L_3$ |
| 11/40 | 3/10 | 3/10 | $U_1,L_3$ |
| 3/10 | 1/3 | 8/25 | $U_1,L_3$ |
| 1/3 | 3/8 | 317/1000 | $U_3,L_5$ |
| 3/8 | 39/100 | 338/1000 | $U_3,L_5$ |
| 39/100 | 2/5 | 352/1000 | $U_3,L_5$ |
| 2/5 | 21/50 | 9/25 | $L_2,U_5,U_3$ |
| 21/50 | 9/20 | 337/1000 | $L_2,U_5,U_3$ |
| 9/20 | 1/2 | 303/1000 | $L_2,U_5,U_3$ |

For $2/5<p<1/2$, $U_3>U_5$. Couple the tests on nested sets of three and five elements. The outcomes counted only by the first test have two hits among the first three and none among the last two. The outcomes counted only by the second have one hit among the first three and two among the last two. Their probabilities have ratio $(n-k-2)/(k-2)>1$. At $p=2/5$ use **both** incident rows of the check. Their omitted lists intersect only in $U_3$, so the change of threshold on five elements is covered.

**Large marked sets.** For $65\le i\le n/2$,
$$
 \sigma^2=ip(1-p)\frac{n-i}{n-1}\ge\frac{3i}{32}.
$$
[Mattner, Theorem 1.1 and Remarks 1.2(a,b)](https://arxiv.org/pdf/2503.20852v2), bounds the distance of the hypergeometric CDF from the matching normal CDF by $0.3440/\sigma$. Evaluating at the mean and taking a left limit there gives
$$
 \min(L_i,U_i)\ge\tfrac12-0.3440/\sigma>9/25.
$$

Here the constant for a half-line is used. At the cutoff the squared margin is
$$
 (7/50)^2(195/32)-(344/1000)^2=2203/2000000>0.
$$

**Reduction to univariate polynomials.** For $i\le64$ let $N=\max(60,2i)$. For $i<20$ use the ten closed bands $[l,h]$ above with their indicated omissions. For $20\le i\le64$ use the single band $[1/4,1/2]$ with $c=9/25$ and no omissions. We show every tested tail is strictly greater than $c$.

For the lower tail take $j=\lfloor ip\rfloor$, for the upper tail take $j=\lceil ip\rceil-1$. Define
$$
 F_j(x)=\frac{1}{(n)_i}\sum_{t=0}^j {i\choose t}(x)_t(n-x)_{i-t}.
$$
At $x=k$ the respective probabilities are $F_j(k)$ and $1-F_j(k)$. For real $x$ in $j\le x\le n/2$ with fixed integer $j$, this polynomial in $x$ is nonincreasing. To see this, use a process stopped upon reaching $j+1$ hits. After $s<i$ steps with $t\le j$ hits, increment with probability $(x-t)/(n-s)$. This belongs to $[0,1]$ since $n-x\ge i$. Counting paths with at most $j$ hits gives exactly $F_j(x)$. Using common uniforms preserves order for increasing parameters since two counts can cross only from equality.

For a lower tail set $q=\min(h,(j+1)/i)$, and for an upper tail set $q=\max(l,j/i)$. Write $q=a/d$ in lowest terms. Put $e=1$ if $q$ equals the indicated threshold fraction, and $e=0$ otherwise. The lower-tail case has $k\le x=(an-e)/d$, and the upper-tail case has $k\ge x=(an+e)/d$. Indeed, crossing the threshold fraction is strict and the cross-products are integers. In each feasible case both arguments lie in $[j,n/2]$. For lower tails, $j\le k\le x\le n/2$. For upper tails, $x\ge nj/i\ge j$ and $x\le k\le n/2$. No probabilistic interpretation is needed for evaluations of the polynomial at infeasible parameters. Thus the tail at $x$ is a lower bound. The unit correction matters even though it disappears in the limit.

Multiply the difference of this lower bound and $c$ by $\operatorname{den}(c)d^i(n)_i$. This gives an integer-coefficient polynomial $P(n)$ of degree at most $i$. The finite check is the following exact identity and sign test:
$$
 P(n)=\sum_{s=0}^i\Delta^sP(N){n-N\choose s},\qquad
 \Delta^sP(N)>0\quad(0\le s\le i).
$$
For clarity, the complete ranges of $j$ are $\lfloor il\rfloor$ through $\lfloor ih\rfloor$ for lower tails, and $\lceil il\rceil-1$ through $\lceil ih\rceil-1$ for upper tails. [verify.py](verify.py) evaluates each polynomial at $N,\ldots,N+i$ and takes adjacent differences, using only integers and rational endpoint arithmetic. All 53,710 coefficients in the 1,482 tests are positive. Newton's identity gives the result for every integer $n\ge N$. The direct check for the 402 smaller pairs independently minimizes the original CDF counts over every marked size. This finishes the proof.

## Consequences

For $n>3k$,
$$
 {n\choose k}M(n,k)=\min\left\{{n-1\choose k-1},{n-3\choose k}\right\}.
$$
For $n\ge4k$ the second count is at least the first. Indeed, their ratio increases with $n$ for fixed $k$, and at $n=4k$ the cross-product difference $(n-k)_3-k(n-1)(n-2)$ is $k(k-1)(11k-4)$.

A nonconstant two-valued zero-sum list with $i$ positive entries is proportional to $i$ copies of $n-i$ and $n-i$ copies of $-i$. Its nonnegative sample event is exactly the upper tail above. Centering a list of nonnegative total subtracts a nonnegative constant from every sample sum. Conversely each marked size produces such a centered list. The minimum count for lists with at most two distinct values and nonnegative total is therefore precisely ${n\choose k}M(n,k)$.

Define $f_2(k)$ as the least $N\ge k$ for which every $n\ge N$ and every such list of length $n$ have at least ${n-1\choose k-1}$ nonnegative $k$-sums. This is the two-valued restriction of [Hartke and Stolee's Conjecture 2](https://arxiv.org/pdf/1302.3636#page=2). For $k\ge3$, $f_2(k)$ is exactly the first $N_k\ge k+3$ with ${N_k-3\choose k}\ge{N_k-1\choose k-1}$. In fact at $n=3k+1$ the cross-product difference is $-k(k-1)(k-2)<0$. The ratio increases because $(n-k)_3/(n)_3$ increases and $k/n$ decreases. Thus $3k+2\le N_k\le4k$. At $n=N_k-1$ take three entries $-(n-3)$ and the remaining entries $3$. Any sample containing a negative has sum at most $3k-n<0$, so this list witnesses failure. The limiting ratio is the root $x>3$ of $(x-1)^3=x^2$, about 3.147899, by dividing the crossing inequalities by $k^3$.

The same calculation evaluates the proposed families of [Ahlswede and Khachatrian, Conjecture 1](https://www.math.uni-bielefeld.de/ahlswede/homepage/public/167.pdf#page=33). For $1\le s\le k$ set $n_s=\lceil ns/k\rceil-1$. The proposed family consists of the samples hitting an $n_s$-set at least $s$ times. For any $i$ take $s=\lfloor ik/n\rfloor+1$. Then $i\le n_s$, so nesting marked sets embeds the strict upper event for $i$ into that family. Conversely $s-1<n_s k/n<s$ since $k<n$. The family itself is exactly the strict upper event at $n_s$. As $\Pr(X_i>ik/n)=1-L_i=1-U_{n-i}$, the largest proposed size is ${n\choose k}(1-M(n,k))$.

Neither computation establishes the corresponding extrema for arbitrary lists or arbitrary cone-independent families.

**Why five is necessary.** This consequence is also implicit in the large-sample theorem above. For $n=5r+1, k=2r$, the pair $(U_3,L_5)$ tends to $(1100,1053)/3125$. For $n=5r-1, k=2r$, the pair $(L_2,U_5)$ tends to $(1125,992)/3125$. These limits follow immediately from the falling factorial formulas. Thus for all sufficiently large $r$, the respective optimizers are uniquely $n-5$ and $5$, by the strict comparisons in the proof. Along $n=5r,k=2r$, the minimum tends instead to $1100/3125$. The restriction to populations having at most five marked or at most five unmarked elements is therefore sharp, even for arbitrarily large populations.

## Examples and verification

The two possible five-element choices matter on opposite sides of $2/5$. For $(n,k)=(18,7)$, the upper-tail counts for marked sizes 3 and 13 are 10,374 and 10,296 out of 31,824, respectively. For $(12,5)$, marked sizes 10 and 5 give 252 and 246 out of 792. At $(10,4)$ the inclusive convention gives the optimum 70 out of 210 at both sizes 3 and 8. [Hartke and Stolee, Appendix A](https://arxiv.org/pdf/1302.3636#page=17) already give all three numerical minima for unrestricted lists.

[verify.py](verify.py) works with lower-tail marked sizes. [examples.py](examples.py) returns an upper-tail optimizer for the original sample size and checks every subset for $1\le k\le n\le12$. [independent.py](independent.py) builds the polynomials directly in the Newton basis, counts the complementary atoms for upper tails, and constructs the threshold cells independently. See the [reproduction instructions](README.md) and [references and overlap](REFERENCES.md).
