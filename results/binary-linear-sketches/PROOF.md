# When can a best binary linear sketch exist?

[Questions, verification and references](README.md) · [Lean proof of the limit and existence criteria](../../lean/SketchResults.lean) · 11 December 2026 · Unrefereed

**Update, 12 December 2026.** The [finite-region proof](FINITE.md) shows that every term of the union in Theorem 2 equals the whole union. Thus inequality (1) is sufficient at every compressed length, and the finite search in §4 can be replaced by this single comparison. See the [formal criterion](../../lean/RegionAnswer.lean).

## The experiment

Under hypothesis $i\in\{0,1\}$, let $X$ be uniform on $\mathbb F_2^n$, independently of $Z$ whose coordinates are independent $\mathrm{Bernoulli}(p_i)$ variables. Set $Y=X+Z$. As in [Cung, Girish and Telatar (CGT), §3](https://arxiv.org/pdf/2611.03979v1#page=6), take distinct $p_0,p_1\in[0,1]$ and write $\rho_i=1-2p_i$. A statistic dominates another if a single stochastic kernel simulates the latter from the former under both hypotheses. A **best** linear sketch must dominate every linear competitor of the prescribed budget.

For $1\le k\le n$, denote by $R_{k,n}$ the set of pairs $(p_0,p_1)$ for which revealing the first $k$ coordinates of each observation dominates every pair of rank-$k$ linear sketches. This is the region of CGT expressed in noise probabilities instead of correlations. We call the coordinate sketch **truncation**.

It suffices to compare experiments $AZ$ over rank-$k$ binary matrices $A$ with $n$ columns. Indeed $(AX,AY)$ gives $AZ$. Conversely, given $AZ$, draw an independent uniform $W$ and return $(AZ+AW,BW)$. This has the law of $(AX,BY)$ because $Y$ is uniform independently of $Z$. Thus each pair is dominated by a common-matrix experiment, and each such experiment is realizable by a pair. In particular any best pair yields a best common matrix. This is the reduction of [Girish, Cung and Telatar (GCT), Theorem 1](https://arxiv.org/pdf/2601.10526v2#page=5).

For unequal budgets take $k$ to be the smaller one, interchanging the parties if needed. The party with the larger budget can send the same $k$ rows and extend them to the required rank by independent rows, whose outputs are then discarded. Every smaller rank is likewise covered by extending a basis of its row space and postprocessing. If $k=0$ every admissible observation is uninformative. If $k=n$ the full observation always dominates.

## 1. The limiting region

**Theorem 1.** Along every sequence $k\to\infty$ with $n\ge k+1$, membership in $R_{k,n}$ converges pointwise to the condition $\rho_0\rho_1\le0$. For every $\varepsilon>0$, all distinct same-sign pairs with both $|\rho_i|\ge\varepsilon$ are excluded simultaneously once $k$ is large enough, uniformly in $n$ and in the separation of the two hypotheses.

The inclusion for $\rho_0\rho_1\le0$ is [CGT, Theorem 1](https://arxiv.org/pdf/2611.03979v1#page=7). That theorem settles the intended two-encoder version of GCT’s numbered Conjecture 1. We treat the separate limiting conjecture at the end of GCT §5.

For equal nonzero signs, interchange the hypotheses and, if necessary, complement all noise bits. The latter only translates each linear sketch by a known vector. We may thus assume

$$
0\le a=p_0<b=p_1<1/2.
$$

Write $P_p$ for probability at parameter $p$, $t_p=p/(1-p)$, and

$$
g_j(p)=1-p+p\,t_p^j,\qquad j\ge1.
$$

The largest ratio of a truncation atom’s probability under $a$ to its probability under $b$ is $L=((1-a)/(1-b))^k$, attained at zero. Thus every event simulated from truncation must have probability under $a$ at most $L$ times its probability under $b$. This follows by multiplying the atom inequalities by the event’s conditional probabilities and summing.

Take $A=[I_k\mid\mathbf1\mid 0]$, with one column of ones and as many zero columns as needed. Its output vanishes exactly when the first $k+1$ bits coincide. Hence

$$
P_p(AZ=0)=(1-p)^{k+1}+p^{k+1}=(1-p)^k g_k(p).
$$

It follows that a **necessary condition** for membership is

$$
g_k(a)\le g_k(b). \tag{1}
$$

For fixed $a<b<1/2$ this fails eventually because $g_k(p)\to1-p$. For the uniform claim, observe that

$$
g_k'(p)=-1+t_p^k\left(1+\frac{k}{1-p}\right).
$$

On $[0,(1-\varepsilon)/2]$ with $0<\varepsilon<1$ this derivative is negative as soon as $(1+2k)((1-\varepsilon)/(1+\varepsilon))^k<1$. This proves Theorem 1.

**Scope of the limit.** The original wording in [GCT, §5](https://arxiv.org/pdf/2601.10526v2#page=9) leaves the rank sequence unspecified. [CGT, §1.3](https://arxiv.org/pdf/2611.03979v1#page=4) discusses both dimensions tending to infinity. The unrestricted statement fails along $k=n$, and growing $n$ alone is insufficient even with compression, as shown in §2 below. If identical hypotheses are included, the entire diagonal must be added to the limiting set because every such experiment is uninformative.

## 2. The sharp envelope over compressed lengths

**Theorem 2.** In the normalized same-sign domain $0\le a<b<1/2$,

$$
\bigcup_{n>k} R_{k,n}=R_{k,k+1}=\{(a,b):g_k(a)\le g_k(b)\}.
$$

The first equality follows by padding any sketch with zero columns. Necessity is (1). For sufficiency take $n=k+1$. Using invertible row operations and a permutation of the independent inputs, reduce the matrix to $[I_k\mid v]$. If $v=0$ the claim is immediate. Otherwise partition the cube into pairs $\{x,x+v\}$. The extra bit flips each pair with probability $p$, preserving its total mass under each hypothesis.

Condition (1) forces $a>0$. Equal-weight pairs are unchanged. Otherwise let $x$ be the lighter vector and let $d\ge1$ be the weight gap. After mixing, the light and heavy atoms have their respective original probabilities multiplied by

$$
g_d(p)=1-p+p\,t_p^d,\qquad h_d(p)=1-p+p\,t_p^{-d}.
$$

We have $g_d(a)\le g_d(b)$ for $d\le k$. Indeed $a(1-t_a^k)\ge b(1-t_b^k)$ by (1). The ratio $(1-t^d)/(1-t^k)$ is nonincreasing on $(0,1)$, since after cancellation of $1-t$ it is the fraction contributed by the first $d$ of $k$ geometric terms. For $0<u<v<1$, cross multiplication reduces this to the inequalities $u^i v^j\ge v^i u^j$ for $i<d\le j<k$. Also $h_d$ decreases since $p\,t_p^{-d}=(1-p)^d/p^{d-1}$.

The larger likelihood ratio, at the lighter atom, thus decreases weakly, and the smaller increases weakly. Their order is preserved. Indeed the mixed heavy-to-light probability ratio is

$$
\frac{t_p+t_p^d}{1+t_p^{d+1}},
$$

which increases with $p$, since $(u+v)/(1+uv)$ increases in each argument on $(0,1)^2$. Hence both new likelihood ratios lie in the old interval.

Here is the required channel. For each output, express its new likelihood ratio as a convex combination of the two distinct old ratios. Allocate its new $b$-mass to the two inputs in those proportions. The allocated totals must equal the original two $b$-masses, by conservation of both the total $b$-mass and the sum weighted by the old ratios, which is the total $a$-mass. These two equations have a unique solution. Dividing the allocations by the corresponding input $b$-masses gives a stochastic kernel with both prescribed output laws. Combining the kernels on the pairs proves sufficiency.

**Sharp width.** Let $\tau\in(0,1)$ be the unique root of

$$
\tau^k(1+k(1+\tau))=1,\qquad r_k=\frac{1-\tau}{1+\tau}.
$$

The left side increases continuously from zero to $1+2k$. The derivative in §1 shows that $g_k$ decreases strictly to $p_*=\tau/(1+\tau)$ and increases strictly thereafter. Thus (1) forces $b>p_*$. Conversely for any such $b<1/2$ choose $a=p_*$ and $n=k+1$. The sharp supremum of $\min_i|\rho_i|$ among the same-sign pairs in the union is therefore $r_k$. Since the root equation gives $\tau\to1$, we get

$$
r_k=\tanh\left(\frac{\log(1+k(1+\tau))}{2k}\right)
\sim\frac{\log(2k)}{2k}.
$$

**Fixed rank one.** For every $n\ge2$, $R_{1,n}=R_{1,2}$. In the normalized domain, let $u=1-2a>v=1-2b>0$. A nonzero rank-one row of weight $m$ has likelihood ratios $(1\pm u^m)/(1\pm v^m)$. The minus ratio is at least $(1-u)/(1-v)$ by geometric summation. For $m\ge2$ the plus ratio is at most $(1+u)/(1+v)$ precisely when

$$
\frac{u-u^m}{1+u}\ \ge\ \frac{v-v^m}{1+v}.
$$

The function on either side factors as $(x-x^2)/(1+x)$ times $1+x+\cdots+x^{m-2}$. Thus the weight-two inequality suffices for every weight. It is exactly (1) for $k=1$, by the zero-event calculation in §1. The two-atom construction above supplies the common kernel. For example $a=2/5$, $b=9/20$ satisfy (1), so this same-sign pair persists at every length with rank one. This proves the fixed-rank caution in Theorem 1.

## 3. Existence of a greatest sketch at every finite size

**Theorem 3.** For distinct interior parameters, a best binary linear sketch exists if and only if truncation is best. If at least one noise parameter is 0 or 1, a best sketch always exists. In particular, outside $R_{k,n}$ one exists exactly when some noise parameter is 0 or 1.

By CGT’s result it remains to treat equal nonzero signs. Again use $0\le a<b<1/2$ and $1\le k<n$.

### Interior parameters

Take $a>0$ and put $q=a/b$. For truncation, the event that all $k$ output bits are one has likelihood ratio $q^k$. We claim that every rank-$k$ matrix $A$ with more than $k$ nonzero columns satisfies

$$
P_a(AZ=s)>q^kP_b(AZ=s)\qquad\text{for every }s\in\mathbb F_2^k. \tag{2}
$$

For the $b$-noise, activate each column independently with probability $2b$. Use independent fair bits on the active set $S$ and zeros elsewhere. Given $S$, the output is uniform on the span of the active columns, of rank $r$, since all fibers of the linear map have the same size. To generate the $a$-noise, thin $S$ independently with retention probability $q$ before using fair bits. Each coordinate is then an independent bit with probability $2bq/2=a$ of being one.

Choose a basis from the columns in $S$. With probability $q^r$ all basis columns survive and the span is unchanged. Thus, conditional on $S$, every output probability after thinning is at least $q^r$ times the original one, hence at least $q^k$ times it.

For strictness, with positive probability $S$ contains all columns. Pick a nonzero column outside the basis. Exchange it for a basis member with nonzero coefficient in its expansion. The new basis can survive while the replaced column is dropped, with positive probability disjoint from survival of the first basis. In both cases the span is the whole space. Averaging gives strictness for every $s$, proving (2).

A common channel preserves this strict inequality at every output of positive $b$-mass. Thus $A$ cannot simulate the all-ones event of truncation. Every remaining rank-$k$ matrix has exactly $k$ nonzero columns, necessarily independent, and is equivalent to truncation by invertible output transformations and permutation symmetry. Consequently even among the larger class of pairs of linear sketches at the stated budgets, a greatest experiment would force truncation itself to be greatest. In particular, when (1) fails, the two sketches from §1 are incomparable and no third admissible linear sketch can dominate both.

### Deterministic endpoints

Take $a=0$. Under $a$ the output is always zero. Set $c_A=P_b(AZ=0)$. The indicator of zero is equivalent to the full experiment, since for a nonzero outcome one can sample the conditional law under $b$. Necessarily a channel simulating another such experiment must preserve the zero outcome. Smaller $c_A$ dominates larger $c_B$ by turning a nonzero outcome into zero with probability $(c_B-c_A)/(1-c_A)$. Here $c_A<1$ since $b>0$ and $k\ge1$.

Thus every minimizer of $c_A$ is best. For an explicit selection rule, enumerate nonnegative integer multiplicities $m_v$ of the nonzero binary $k$-vectors, with spanning support and sum $n$. Minimize

$$
2^{-k}\sum_{u\in\mathbb F_2^k}(1-2b)^{\sum_{v:\,u\cdot v=1}m_v}.
$$

Return the matrix with those column multiplicities, breaking ties lexicographically in a fixed vector order. Indeed the indicator of zero is $2^{-k}\sum_u(-1)^{u\cdot AZ}$ and independence gives the displayed expectation. Replacing a zero column by any nonzero column decreases this expectation strictly since $0<1-2b<1$, every exponent weakly increases and some increase strictly. This proves completeness of the finite search. It assumes exact comparisons at the supplied parameter and makes no efficiency claim.

The objective is the classical probability of undetected error of the binary code $\ker A$ plus the no-error mass $(1-b)^n$. See [Baldi, Chiaraluce and Kløve, Appendix III](https://arxiv.org/pdf/0712.2245#page=24). The order comparison explains its use here. In this regime $g_k(0)=1>g_k(b)$, so truncation really is suboptimal. Opposite signs, including the two deterministic extremes, were already covered by CGT.

## 4. Deciding an individual instance

If “outside” refers to the opposite-sign region, Theorem 3 still gives a finite decision and identification procedure. For a distinct same-sign interior pair, enumerate the systematic matrices $[I_k\mid V]$, which cover all full-rank sketches up to equivalence. Compute for each experiment the function

$$
J(\gamma)=\sum_s \max\{P_a(s)-\gamma P_b(s),0\}.
$$

By [CGT, Fact 1](https://arxiv.org/pdf/2611.03979v1#page=6), truncation dominates exactly when its $J$ is at least the competitor’s for every $\gamma\ge0$. It suffices to test the $k+1$ likelihood ratios of truncation. At zero the functions agree. Between adjacent breakpoints of truncation its function is affine and the other is convex. Above the largest breakpoint the competitor must vanish if it vanishes there, by nonnegativity and monotonicity. Thus with exact arithmetic this finite test tells whether to return truncation or report that no best linear sketch exists.

The [inductive construction](FINITE.md) now gives the exact boundary also for $k>1$ and $n>k+1$. The results above are independent of finite computations.

## Notation clarification

Correction of 11 December 2026. Our original citation did not distinguish the two-encoder statement from the display in [GCT v2, p. 6](https://arxiv.org/pdf/2601.10526v2#page=6). That display uses $(GX,GY)$ with $k$ given by the smaller rank of $G,H$. The two-encoder comparison in [CGT, Theorem 1](https://arxiv.org/pdf/2611.03979v1#page=7) uses $(GX,HY)$ in this notation. It is this latter statement that we use.

The distinction matters. Set $n=2$, $G=I_2$, $H=(1,0)$, $p_0=1/4$ and $p_1=3/4$. Then $k=1$. Under one-bit truncation the likelihood ratio of hypothesis 0 to hypothesis 1 is at most 3, so every event after a common stochastic channel also has probability under hypothesis 0 at most three times its probability under hypothesis 1. For $(GX,GY)$, the event $X=Y$ has probabilities $9/16$ and $1/16$. The literal display therefore fails. This clarification changes neither theorem proved here.
