# Discrete dispersive orders, their limits and the binomial cutoff

Andreas Eberl and Bernhard Klar ask how far the classical dispersive order can be extended to discrete laws. We address [*Defining Dispersion: A Fundamental Order for Univariate Discrete Distributions*, ALEA 22 (2025), 859–888](https://doi.org/10.30757/ALEA.v22-34), §§3.2, 3.4, 5.2 and 6, and [its published supplement, §§B.1–B.2](https://alea.impa.br/articles/v22/22-34%20-%20Supplementary%20Material.pdf#page=36).

1. **Rigidity.** A transitive relation agreeing with the classical order on nested CDF ranges must be exactly the classical order. This rules out every proper extension, independently of how its comparisons are chosen.
2. **The proposed sum of gaps.** Under the cumulative-probability reading of §6, the proposed relation fails transitivity on three uniform empirical laws with 3, 4 and 7 atoms. It does differ from the classical order on nested ranges.
3. **Weak limits.** Eventual discrete $\wedge$-order implies classical order in the limit if either limiting law is atomless. We give the exact rank adjustment needed in the finite comparison and a converse approximation theorem.
4. **Geometric and Poisson laws.** Exactly six extra pairs survive on the geometric grid of hundredths. Distinct Poisson laws never compare, even at arbitrarily large ratios of means.
5. **Symmetric binomials.** For sample sizes $m<n$, the transition occurs at $n/m\sim 12.23927799\ldots$. We give the exact finite test and prove the sharp leading constant.
6. **Unequal biases.** We obtain the leading cutoff uniformly for both success probabilities in a fixed compact subinterval of $(0,1)$. The fair pair uniquely minimizes it. The two tails may exchange roles at logarithmic order.
7. **The upper edge.** We determine the largest signed displacement of a failed comparison from the larger of the two logarithmically corrected tail thresholds. Its limit is strictly less than $-8.300335706150$ on each compact square. In particular, $n\ge U_m-8.3$ suffices eventually, where $U_m$ is defined in §7. A positive next term matters at equality.

Sections 1–5 address the questions in the paper. Sections 6–7 strengthen the binomial result. Section 8 specifies which steps have formal proofs.

## 1. Rigidity by a common refinement

Write $Q_F(u)=\inf\{x:F(x)\ge u\}$ for $0<u<1$, $\Delta_F(u,v)=Q_F(v)-Q_F(u)$, and $C_F=F(\mathbb R)\cap(0,1)$. The [classical dispersive order](https://arxiv.org/html/2406.02124v3#S2.Thmtheorem2) is
$$
F\le_{\rm disp}G\quad\Longleftrightarrow\quad
\Delta_F(u,v)\le\Delta_G(u,v)\quad(0<u<v<1).
$$

The problem is motivated by [§3.2](https://arxiv.org/html/2406.02124v3#S3.SS2) and the heuristic in [§3.4](https://arxiv.org/html/2406.02124v3#S3.SS4), already discussed in [Eberl's 2022 dissertation, §7.2, pp. 171 and 176](https://publikationen.bibliothek.kit.edu/1000148810/149051301#page=186). The qualification **proper** matters because the classical order itself is transitive.

**Theorem 1.** Let $\mathcal C$ be a class of real probability laws closed under forming the law with quantile $Q_G+\varepsilon Q_F$ for $F,G\in\mathcal C$ and arbitrarily small $\varepsilon>0$. Let $R$ be a transitive relation on $\mathcal C$ such that
$$
 C_F\subseteq C_G\quad\Longrightarrow\quad
 (F\,R\,G\ \Longleftrightarrow\ F\le_{\rm disp}G).
$$
Then $R$ is $\le_{\rm disp}$ on all of $\mathcal C$. The theorem applies to all real laws, to the paper's $\mathcal D_0$, to all nondegenerate finite laws, and to empirical laws with arbitrary sample sizes and ties.

**Proof.** For $r\in(0,1)$,
$$
 r\in C_F\quad\Longleftrightarrow\quad F(Q_F(r))=r
 \quad\Longleftrightarrow\quad Q_F(v)>Q_F(r)\ \text{for every }v>r,\ v<1.
$$
Indeed $Q_F(v)\le x$ precisely when $v\le F(x)$. If $F$ attains $r$ at $x$, then $Q_F(r)\le x$ and $r\le F(Q_F(r))\le F(x)=r$. In particular $F\le_{\rm disp}G$ implies $C_F\subseteq C_G$, hence $F\,R\,G$.

Conversely suppose $F\,R\,G$. Take $Q_H=Q_G+\varepsilon Q_F$. This is a quantile function since it is finite, nondecreasing and left-continuous on $(0,1)$, or equivalently use its value at a uniform random rank. Its increments are
$$
 \Delta_H=\Delta_G+\varepsilon\Delta_F.
$$
Therefore $C_F\cup C_G\subseteq C_H$ and $G\le_{\rm disp}H$. The hypothesis gives $G\,R\,H$, transitivity gives $F\,R\,H$, and the hypothesis again gives $F\le_{\rm disp}H$. Thus $(1-\varepsilon)\Delta_F\le\Delta_G$. Send $\varepsilon$ down to zero.

For [the class $\mathcal D_0$ in Definition 3.1](https://arxiv.org/html/2406.02124v3#S3.Thmtheorem1), the quantiles are step functions with cuts locally finite in $(0,1)$, possibly accumulating at 0 or 1. The new cuts are exactly the union of the two sets of cuts, still locally finite, with a positive gap at every cut. This gives an interval of integer indices as required. Finite sets of cuts remain finite, and rational cut levels remain rational. $\square$

**Finite obstruction.** Even the following three laws suffice to rule out an extension agreeing also with the authors' lattice comparisons. Take $F,G$ uniform on $(0,2)$ and $(0,2,4)$ respectively, where the tuples list atoms, and $H$ on $(0,2,3,5)$ with masses $(2,1,1,2)/6$. Both discrete orders in [Definition 3.4](https://arxiv.org/html/2406.02124v3#S3.Thmtheorem4) compare $F$ below $G$ since the masses decrease and the gaps are all 2. At the cuts $1/3,2/3$ of $G$, the gaps of $H$ are both 2, so $G\le_{\rm disp}H$. Yet $C_F=\{1/2\}\subset C_H$ and the gap there decreases from 2 to 1. Thus $F\not\le_{\rm disp}H$.

## 2. The cumulative comparison in §6

For a law in $\mathcal D_0$, each $r\in C_F$ labels the gap
$$
 d_F(r)=Q_F(r+)-Q_F(r)>0.
$$
The open intervals between successive cuts, with 0 or 1 used at an end when needed, are the **atom intervals**. Their lengths are the atom masses. In particular
$$
 \Delta_F(u,v)=\sum_{r\in C_F\cap[u,v)}d_F(r).
 \tag{1}
$$
This proves the gap test used above. On nested cut sets the classical comparison holds exactly when every gap of the first law is at most the gap of the second at the same cut.

Both of [Eberl and Klar's published discrete relations](https://arxiv.org/html/2406.02124v3#S3.Thmtheorem4) require that every overlapping pair of open atom intervals $I$ of $F$ and $J$ of $G$ satisfy $|J|\le |I|$. Retain that condition. Write $r_-,r_+$ for the neighboring cut levels of $F$ on either side of $r$, using 0 or 1 if necessary. Denote the alternative in [§6, p. 886](https://arxiv.org/html/2406.02124v3#S6.p2) by $F\preceq_\Sigma G$ when in addition, for every $r\in C_F$,
$$
 d_F(r)\le\sum_{s\in C_G\cap(r_-,r]}d_G(s),
 \qquad
 d_F(r)\le\sum_{s\in C_G\cap[r,r_+)}d_G(s).
 \tag{2}
$$

**Notation in the source.** Section 6 describes grouping the constant intervals of $G$ by their levels between adjacent constant intervals of $F$. Its displayed indices use $p_i,q_j$, which Proposition 3.2 uses for individual masses. In (2) the indices in those inequalities are read as cumulative levels $F(x_i),G(y_j)$, in accordance with the prose and the nearest-neighbor description in Proposition 3.17. [Eberl's dissertation, §8.1, p. 221](https://publikationen.bibliothek.kit.edu/1000148810/149051301#page=231) discusses the proposal in terms of neighboring levels. A literal mass reading would give an empty sum for the source's $[p_{a-1},p_a)$ even for a uniform law compared to itself, since two consecutive masses coincide. Proposition 2 concerns (2). A separate example below treats individual masses. Theorems 1 and 3 do not depend on this interpretation.

**Proposition 2.** The transitivity conjecture for (2) is false. Its asserted non-equivalence to the classical order on nested ranges holds.

**Proof.** Let $m>2$. Take uniform masses in each row, the first support point 0, and the listed successive spacings.

| Law | Atoms | Spacings |
|---|---:|---|
| $F$ | 3 | $m,m$ |
| $G$ | 4 | $m+1,m+1,m+1$ |
| $H$ | 7 | $m+2,m+2,1,1,m+2,m+2$ |

The atom comparisons are strict and no two rows share an interior cut. Thus in each open atom interval of the first law we simply sum the gaps of the second law. For $F,G$ the three sums are all $m+1$. For $G,H$ the four sums are $m+2,m+3,m+3,m+2$. Both comparisons hold strictly. But the middle third contains only $3/7$ and $4/7$ of the cuts of $H$, with combined gap 2. Hence $F\not\preceq_\Sigma H$. The ratio $2/m$ can be arbitrarily small. All comparisons persist under sufficiently small perturbations of masses and spacings.

For non-equivalence, take two equally likely atoms distance $m$ apart and four equally likely atoms with spacings $m,1,m$. Both sums at $1/2$ equal $m+1$ whereas the actual gap at $1/2$ is 1. Conversely, classical order implies (2) because a common cut contributes to both sums and the second partition refines the first. $\square$

**Minimality among uniform masses.** Seven is the smallest possible largest support size. For an ordered chain of uniform laws the atom counts $a,b,c$ are nondecreasing. Equality at either step gives pointwise domination of the corresponding spacings, so a counterexample needs $a<b<c$. The mass condition always composes by choosing a rank in each open overlap away from the middle cuts. The first and last atom intervals of $F$ always pass (2) for $H$. Indeed, for every contributing $G$ cut at the lower end sum its left block of $H$ gaps, and at the upper end use its right block. The blocks in each sum are disjoint and stay in the required interval. This rules out $a=2$.

For $3\le a<b<c\le6$ the following table checks the remaining intervals. For each interior $F$ atom interval with endpoints $s,t$, the middle column lists its $G$ cuts. The last two columns give the $H$ cuts that pay for them using disjoint whole blocks from (2) for $G,H$. Each column lies in its required half-open interval.

| $(a,b,c)$ | $G$ cuts | $[s,t)$ | $(s,t]$ |
|---|---|---|---|
| $(3,4,5)$ | $1/2$ | $2/5$ | $2/5$ |
| $(3,4,6)$ | $1/2$ | $1/3,1/2$ | $1/2,2/3$ |
| $(3,5,6)$ | $2/5,3/5$ | $1/3,1/2$ | $1/2,2/3$ |
| $(4,5,6)$, second interval | $2/5$ | $1/3$ | $1/3$ |
| $(4,5,6)$, third interval | $3/5$ | $2/3$ | $2/3$ |

Thus all remaining comparisons compose, proving minimality.

**If the printed symbols are taken literally.** The first lower endpoint $p_0$ would then need a convention. Set it to zero, keep the same atom-overlap condition, and in the two sums use individual masses in place of cumulative levels. Even this different rule is nontransitive. Use spacings 1 in $F$, 2 in $G$ and 3 in $H$. In support order, take the respective masses in hundredths to be
$$
 F:(15,20,65),\qquad G:(10,12,16,27,35),\qquad
 H:(8,5,11,14,22,5,28,7).
$$
To verify the mass inequalities, the cumulative endpoints in hundredths are $(15,35,100)$, $(10,22,38,65,100)$ and $(8,13,24,38,60,65,93,100)$. Each overlapping mass strictly decreases at both steps. For $F,G$, the available nonfinal masses of $G$ include $10,16,27$, one strictly inside each successive interval of $(0,15,20,65)$. For $G,H$, the nonfinal masses of $H$ include $8,11,14,22,28$, one strictly inside each successive interval of $(0,10,12,16,27,35)$. This suffices for both sums at each step. Yet no mass of $H$ lies between 15 and 20, so $F,H$ fail. The uniform-law observation above already rules out equivalence with classical order for this literal convention.

## 3. Exact rank adjustment and weak limits

Write $F\le_\wedge G$ for the paper's $\le_{\rm disp}^{\land\text{-disc}}$. Along with the mass condition, this requires $d_F(r)\le d_G(s)$ whenever the atom intervals immediately to the left of $r,s$ overlap and those immediately to their right also overlap. This is precisely Definitions 3.3–3.4.

Let $\rho(F,G)$ be the supremum of the lengths of the open atom intervals of $G$ containing an interior cut of $F$, with empty supremum 0. Put $M(F)=\sup_x\Pr_F\{x\}$.

**Theorem 3.** If $F\le_\wedge G$, then $\rho(F,G)\le\min\{M(F),M(G),1/2\}$. Furthermore $\rho(F,G)$ is the **least** $D\ge0$ for which, for every $a,b\ge0$ with $a+b=D$,
$$
 \Delta_F(u,v)\le Q_G(v+b)-Q_G(u-a)
 \quad\text{whenever }0<u-a\le u<v\le v+b<1.
 \tag{3}
$$
For the symmetric split alone, the least padding on each side is
$$
 \delta(F,G)=\sup_{r\in C_F}\inf_{s\in C_G}|r-s|\ \le\ \rho(F,G)/2.
$$

**Proof.** If a cut $r$ of $F$ lies in an atom interval $(l,h)$ of $G$, its length $q=h-l$ is at most both adjacent atom masses of $F$ by the overlap condition. This proves the bound. It also gives
$$
 r_- \le r-q<l<r<h<r+q\le r_+.
$$
Thus $l,h$ are interior cuts of $G$. At each of these cuts both required overlaps hold, so $d_G(l),d_G(h)\ge d_F(r)$. At a shared cut the same comparison holds directly.

For a fixed split $a,b\ge0$ the exact criterion for (3) is
$$
 \text{for every unshared cut }r\in(l,h),\qquad
 r-l\le a\quad\text{or}\quad h-r\le b.
$$
If both fail, choose $u=r$ and $v>r$ sufficiently near $r$. The enlarged interval stays strictly inside $(l,h)$, so the right side is zero and the left positive. Conversely, match shared cuts to themselves. Match an unshared cut to $l$ whenever $r-l\le a$, and to $h$ otherwise. Every match lies within the required padding. They are strictly increasing. Indeed each open target interval contains at most one source cut and both endpoints lie strictly between its neighbors. A collision could only join consecutive unshared $r<s$ rounded right and left to a common $c$. But $c-l\le s-r$ by the mass condition, so $r-l\le s-c\le a$, contradicting the right rounding. Sum the matched gaps of $[u,v)$ in $[u-a,v+b)$ to obtain (3).

If $a+b\ge\rho$ the alternatives cannot both fail. Conversely if $D<\rho$, pick an interval with $q=h-l>D$ and split $D$ proportionally to $r-l,h-r$. Both alternatives fail there. Setting $a=b$ instead makes the criterion exactly the nearest-cut distance bound in the statement. This proves both optimal constants. $\square$

The one-sided matching in [Eberl's dissertation, pp. 180–181](https://publikationen.bibliothek.kit.edu/1000148810/149051301#page=190) and the [supplement's proofs of Propositions 3.10–3.11](https://arxiv.org/pdf/2406.02124v3#page=44) already supplies the ingredient for passage to an atomless limit. The criterion above also handles asymmetric padding and proves necessity for each split. A related assignment for a different comparison by maximal interval probabilities appears in [Eberl, Klar and Suárez-Llorens, Theorem 4.1](https://publikationen.bibliothek.kit.edu/1000192765/180042832#page=10).

**Corollary 4 (the limit question in [§6, p. 887](https://arxiv.org/html/2406.02124v3#S6.p5)).** Suppose $F_n,G_n\in\mathcal D_0$, $F_n\Rightarrow F$ and $G_n\Rightarrow G$ weakly, and $F_n\le_\wedge G_n$ eventually. If $\delta_n=\delta(F_n,G_n)\to0$, in particular if **either** $F$ or $G$ is atomless, then $F\le_{\rm disp}G$.

See also [Eberl's dissertation, §8.3, p. 231](https://publikationen.bibliothek.kit.edu/1000148810/149051301#page=241) for the limit problem.

**Proof.** Weak convergence to an atomless law implies uniform convergence of CDFs. Indeed, cut the continuous limit CDF into finitely many intervals with increments at most $\eta$, including the tails, use pointwise convergence at their finite endpoints and monotonicity, then let $\eta\downarrow0$. Each jump of an approximating CDF is bounded by twice the uniform error. Theorem 3 now gives $\delta_n\to0$ in either atomless case.

At any continuity point $t\in(0,1)$ of $Q_F$, $Q_{F_n}(t_n)\to Q_F(t)$ for $t_n\to t$. To see this, bracket $Q_F(t)$ by arbitrarily close CDF continuity points $x< Q_F(t)<y$ with $F(x)<t<F(y)$. The right strict inequality is possible by right continuity of $Q_F$ at $t$. The bracket persists for large $n$. The same argument applies to $G$.

Take common quantile continuity points $u<v$ and use (3) with $a=b=\delta_n$. Passing to the limit gives $\Delta_F(u,v)\le\Delta_G(u,v)$. The common continuity points are dense because monotone functions have at most countably many discontinuities. Approach each endpoint from below and use left continuity to recover all $0<u<v<1$. $\square$

**Converse and scope.** Every classically ordered pair of real laws is such a weak limit with vanishing maximal masses. For $n\ge2$, give weight $1/n$ to the respective points
$$
 x_i=Q_F((i-1/2)/n)+i/n^2,\qquad
 y_i=Q_G((i-1/2)/n)+i/n^2,\quad 1\le i\le n .
$$
Both lists are strictly increasing, and the corresponding spacings are ordered. Both discrete orders therefore hold. Evaluating at a common uniform rank gives almost sure convergence off the countable set of quantile discontinuities and hence weak convergence. Without any condition on the limits or the cut intervals, the constant sequence given by the two uniform laws $F,G$ in the finite obstruction above already fails the conclusion.

For the cumulative reading (2), the original limit question also has a positive answer when $F$ is atomless. The right-hand blocks $[r,r_+)$ for $r\in C_F\cap[u,v)$ are disjoint and all lie in $[u,v+M(F))$. Summing (2) gives (3) with $a=0,b=M(F)$ whenever $v+M(F)<1$, and the same limit proof applies.

## 4. Which geometric and Poisson laws are comparable?

On consecutive integer supports all spacings equal 1. Thus either of the two relations in Definition 3.4 holds precisely when the atom mass comparison holds. The first pair of atoms must overlap when both supports have a least point.

### Geometric laws

[Eberl and Klar, Theorem 5.3 and the discussion of Figure 10](https://arxiv.org/html/2406.02124v3#S5.SS2) give a sufficient region and ask whether the extra numerical points are real. Their [supplement, pp. 34–35](https://arxiv.org/pdf/2406.02124v3#page=70) gives the overlap inequalities. Keeping the endpoint rounding gives the exact answer.

**Theorem 5.** For $F=\mathrm{Geom}(p)$, $G=\mathrm{Geom}(q)$ with $0<q<p<1$, put $\lambda=1-q$ and $\alpha=\log(1-p)/\log\lambda$. Then
$$
 F\le_\wedge G \quad\Longleftrightarrow\quad
 q\le p\lambda^{\sigma},\qquad
 \sigma=\begin{cases}
 1-1/b &\text{if }\alpha=a/b\text{ in lowest terms},\\
 1 &\text{if }\alpha\text{ is irrational}.
 \end{cases}
$$
The reverse comparison fails at the first atom.

**Proof.** Under the increasing coordinate $w=\log(1-u)/\log\lambda$ on ranks, the open atom intervals become $(i\alpha,(i+1)\alpha)$ and $(j,j+1)$, with $i,j\ge0$. The largest competing $G$ mass is at the first overlapping index $j=\lfloor i\alpha\rfloor$, including when $i\alpha$ is integral. Thus the test is
$$
 q\lambda^{\lfloor i\alpha\rfloor}\le p\lambda^{i\alpha}
 \quad\text{for every }i\ge0 .
$$
The supremum of the fractional parts of $i\alpha$ is $\sigma$. In the rational case the residues run through all multiples of $1/b$ modulo 1. For irrational $\alpha$, the pigeonhole principle gives positive multiples arbitrarily close to integers. If the fractional part is a small positive $\delta$, multiplying again by $\lfloor1/\delta\rfloor$ gives a fractional part above $1-\delta$. This proves the formula. $\square$

The sufficient condition in Theorem 5.3 is $q\le p\lambda$, so it is exact off the countable union of rational-exponent curves. On the exact grid $p,q\in\{1/100,\ldots,99/100\}$ with $0<q<p<1$, the **six** additional pairs are
$$
 (p,q)=(1-k^2/100,1-k/10),\qquad k=1,2,3,4,5,6.
$$
Indeed, if $\alpha=a/b$ is rational, then $1-p=t^a,\ 1-q=t^b$ for a rational $0<t<1$ by Bézout's identity. The reduced denominator of $t$, raised to $a$, divides $100=2^2 5^2$. Hence $a=2,b=1$ and $t=k/10$ for $1\le k\le9$. All nine compare, and exactly $k\le6$ violate $t(1+t)\ge1$. This concerns the exact grid, independently of numerical plotting tolerances.

For instance, at the green cell centered at $(p,q)=(.97,.81)$ in [Figure 10](https://alea.impa.br/articles/v22/22-34.pdf#page=27), the open survival intervals $(.0009,.03)$ and $(.006859,.0361)$ overlap, yet the target mass $.029241$ exceeds $.0291$. This compares the displayed coordinates only. The figure does not determine the numerical inputs used to generate it.

### Poisson laws

[Supplement B.2 and Figure B.3, pp. 37–38](https://arxiv.org/pdf/2406.02124v3#page=73) ask whether an apparent region of comparability could be a numerical effect.

**Theorem 6.** No two different positive Poisson parameters give comparable laws under either discrete order. In the direction allowed by the first atom, violations occur arbitrarily far out in the tail.

**A general tail obstruction.** Let $S_i,T_i$ be strictly decreasing positive inclusive tails on the nonnegative integers tending to zero. Suppose for all sufficiently large $i$ and all $j\ge i$ one has
$$
 S_i\le T_i,\qquad 2T_{j+2}S_i<T_j S_{i+1},
$$
and, for each fixed nonnegative integer $c$, one has $T_{i+c}>2S_i$ at arbitrarily large $i$. Then there are arbitrarily far-out overlapping atoms with the target mass strictly greater.

Otherwise take $i$ beyond all exceptions and define $j=j_i$ by $T_j\ge S_i>T_{j+1}$. Thus $j_i\ge i$, and the tail intervals overlap in positive length. Mass comparison gives
$$
 T_j-T_{j+1}\le S_i-S_{i+1},\qquad
 T_{j+1}\ge S_{i+1},\qquad T_j<2S_i .
$$
Consequently $j_{i+1}\ge j_i+1$. The two-step bound implies $T_{j+2}<S_{i+1}$, so equality holds. Hence $j_i=i+c$ eventually, contradicting the fixed-translate hypothesis.

**Application.** Let $0<\lambda<\mu$ and denote the masses at $i$ by $p_i,q_i$ with inclusive tails $S_i,T_i$. The reverse direction fails at the first atom since $p_0>q_0$. For all sufficiently large $i$ one has $p_i\le S_i\le2p_i$ and $q_i\le T_i\le2q_i$, by summing the bounds from the successive mass ratios $\lambda/(i+1)$ and $\mu/(i+1)$. Thus for $j\ge i$,
$$
 \frac{S_{i+1}}{S_i}\ge\frac{\lambda}{2(i+1)},\qquad
 2\frac{T_{j+2}}{T_j}\le\frac{4\mu^2}{(i+1)(i+2)}.
$$
The second bound is strictly smaller than the first for $i+2>8\mu^2/\lambda$. Finally
$$
 \frac{q_{i+c}}{p_i}=e^{\lambda-\mu}(\mu/\lambda)^i
 \frac{\mu^c}{(i+1)\cdots(i+c)}\longrightarrow\infty .
$$
This gives both the eventual dominance (use $c=0$) and every fixed-translate inequality. The obstruction applies. $\square$

## 5. The sharp asymptotic cutoff for symmetric binomials

[Supplement B.1 and Figure B.2, pp. 36–37](https://arxiv.org/pdf/2406.02124v3#page=72) ask for conditions on $m<n$ and report a broad transition region in numerical comparisons. Write $B_N=\mathrm{Bin}(N,1/2)$, $p_N(k)=2^{-N}\binom{N}{k}$ and $P_N(k)=\sum_{i=0}^k p_N(i)$, with $P_N(-1)=0$.

**Theorem 7.** For $0\le k<m/2$ let $j(k)=\min\{j:P_n(j)\ge P_m(k)\}$. The exact finite test is
$$
 B_m\le_\wedge B_n
 \quad\Longleftrightarrow\quad
 p_n(j(k))\le p_m(k) \quad(0\le k<m/2).
 \tag{4}
$$
Define
$$
 I(z)=\tfrac{1}{2}\big((1+z)\log(1+z)+(1-z)\log(1-z)\big),
 \qquad c_*=\frac{I(1)}{I(1/3)}
 =\frac{\log2}{(5/3)\log2-\log3}=12.23927799\ldots
$$
with $0\log0=0$. For every $\eta>0$, for all sufficiently large $m$ and **all** integers $n>m$,
$$
 \begin{array}{ll}
 n/m\le c_*-\eta &\Longrightarrow B_m\not\le_\wedge B_n,\\
 n/m\ge c_*+\eta &\Longrightarrow B_m\le_\wedge B_n .
 \end{array}
 \tag{5}
$$
Both discrete orders give the same answer. This determines the leading constant, without asserting monotonicity in $n$ or resolving the width of the transition at lower order.

**Finite test.** For $k<m/2$ we have $P_m(k)\le1/2$, and $j(k)\le\lfloor n/2\rfloor$ is the last overlapping atom of $B_n$. Its mass is the largest among those overlaps. Reflection handles the upper half. If $m$ is even the central mass dominates every $p_n(j)$ because convolution with a probability law cannot increase the maximum mass. This proves (4).

As an exact small example, $(m,n)=(2,4)$ passes, although the cell centered there in [Figure B.2](https://alea.impa.br/articles/v22/22-34%20-%20Supplementary%20Material.pdf#page=37) is red. With denominator 16 the weights are $(4,8,4)$ and $(1,4,6,4,1)$. Each outer source interval meets target weights 1 and 4, and the center dominates 6. Equality of masses is allowed. The test fails at $(2,5)$ and passes again at $(2,6)$, so finite monotonicity in $n$ fails.

**Tail estimates.** Put $z=1-2k/N$ for $0\le k\le N/2$. Uniformly,
$$
 -\log P_N(k)=N I(z)+O(\log(N+1)).
 \tag{6}
$$
Indeed the sum is between one and $N+1$ times its last term, and Stirling's formula gives the asserted logarithmic error for that term, including $k=0$ directly. If $Nz^2\to\infty$, then
$$
 \frac{p_N(k)}{P_N(k)}\sim\frac{2z}{1+z}.
 \tag{7}
$$
To verify (7), sum backwards from $k$. The successive ratios $(k-i)/(N-k+i+1)$ are bounded by $(1-z)/(1+z)$. Along any subsequence with $z\to z_0>0$, geometric domination gives the limit $(1+z_0)/(2z_0)$ for the sum relative to its last term, allowing zero terms beyond the support. If $z\to0$, those ratios are $1-(2+o(1))z$ uniformly for $0\le i\le A/z$ for each fixed $A$, since $Nz^2\to\infty$. The truncated geometric lower bound gives a limit inferior of at least $1-e^{-2A}$ for $2zP_N(k)/p_N(k)$, and the geometric upper bound gives a limit superior at most 1. Let $A\to\infty$. In this latter regime Stirling and (7) also give
$$
 -\log P_N(k)=NI(z)+\log(\sqrt N z)+O(1)\sim Nz^2/2.
 \tag{8}
$$

**Above the cutoff.** First suppose $n/m\to c$ with $c_*<c<\infty$. If (4) fails along a subsequence, choose a failing $k$ and put $j=j(k)$, $z=1-2k/m$, $y=1-2j/n$. Pass to a subsequence on which $z$ and $y$ have limits $z_0,y_0$.

If $z_0>0$, then $I(z_0)=cI(y_0)$ by (6) and
$P_n(j-1)<P_m(k)\le P_n(j)$. Here $j\ge1$ since $2^{-n}<2^{-m}$, so (6) applies also at $j-1$. We have $0<y_0<1$. By (7),
$$
 \frac{p_n(j)}{p_m(k)}
 \le \frac{p_n(j)/P_n(j-1)}{p_m(k)/P_m(k)}
 \longrightarrow \frac{2y_0/(1-y_0)}{2z_0/(1+z_0)}
 \quad\text{on the right-hand side}.
 \tag{9}
$$
This last constant is less than 1. Indeed for $0<z\le1$,
$$
 \frac{I(z)}{I(z/(1+2z))}\le\frac{I(1)}{I(1/3)}.
$$
For a direct proof, $I(z)=\sum_{\ell\ge1}z^{2\ell}/(2\ell(2\ell-1))$. For any fixed $s\ge1$, $I(z)/I(z/s)$ increases weakly with $z$ since cross multiplication and pairing indices $\ell>h$ gives products of two nonnegative differences, one in powers of $z$ and one in inverse powers of $s$. It also increases with $s$. Take $s=1+2z\le3$. Consequently $y_0<z_0/(1+2z_0)$, as claimed.

If $z_0=0$, (6) gives $y_0=0$. Pass to a further subsequence. When $\sqrt m z$ has a finite limit $t$, the central limit theorem and the quantile bracket give $\sqrt n y\to t$, by continuity and strict increase of the normal CDF. Stirling's local estimate $p_N(k)\sim \sqrt{2/(\pi N)}e^{-t^2/2}$ at such ranks gives $p_n(j)/p_m(k)\to c^{-1/2}<1$. When $\sqrt m z\to\infty$, the same quantile bracket and the central limit theorem imply $\sqrt n y\to\infty$. Applying (8) at $k,j,j-1$ gives $ny^2\sim mz^2$. The right side of the inequality in (9) is now asymptotic to $y/z\to c^{-1/2}<1$. All cases contradict failure.

This proves the upper assertion uniformly on any compact ratio interval above $c_*$ by subsequence extraction. To include unbounded ratios, fix an integer $L>c_*+\eta$. While the remaining ratio is above $L^2$, increase the smaller index by a factor $L$, then use the compact interval $[c_*+\eta,L^2]$ for the last comparison. These comparisons compose because the mass condition is transitive. In an open overlap of the first and last atom intervals, choose a rank off the countable middle cut set and compare both masses with the middle mass there.

**Below the cutoff, $1<c<c_*$.** Suppose (4) holds along a sequence $m\to\infty$, $n/m\to c$ in this range. For every fixed $k\ge0$, put $j_k=j(k)$. Since $P_m(k)\sim2^{-m}m^k/k!$, (6) and the quantile bracket give $j_k/n\to\tau$ where
$$
 0<\tau<1/3,\qquad I(1-2\tau)=(\log2)/c.
$$
Set $R=(1-\tau)/\tau>2$ and $R_m=(n-j_0)/(j_0+1)\to R$. From (4) and (7),
$$
 1\le A_k:=P_n(j_k)/P_m(k)\le R/(R-1)+o(1)
 \quad\text{for each fixed }k.
 \tag{10}
$$
Write $h_k=j_k-j_0$. Between these indices consecutive masses grow by a factor bounded away from 1, and their total ratio is $O_k(m^k)$ by (7) and (10). Thus $h_k=O_k(\log m)$. Multiplying the exact successive ratios gives
$$
 \frac{P_n(j_k)}{P_n(j_0)}
 =(1+o(1))R_m^{h_k},
$$
since the logarithmic error for the masses is $O_k((\log m)^2/n)$ and the two tail-to-mass factors have the same limit. Hence
$$
 \log_{R_m} A_k=\log_{R_m}A_0+h_k
 -k\log_{R_m}m+\log_{R_m}(k!)+o(1).
$$
Pass to a subsequence with $\log_{R_m}A_0\to\theta$ and $\log_{R_m}m\to\phi$ modulo 1. For every fixed $k$, (10) now forces
$$
 \theta-k\phi+\log_R(k!)\pmod1
 \ \in [0,\log_R(R/(R-1))].
$$
The right side is a proper closed arc since $R>2$. This is impossible. The increments $\log_R k-\phi$ have arbitrarily long runs with fractional parts in $(\delta,2\delta)$ for each $0<\delta<1/2$, by taking consecutive integers in $(R^{a+\phi+\delta},R^{a+\phi+2\delta})$ for large integral $a$. Choose $2\delta$ smaller than the length of the omitted arc. A run of more than $1/\delta$ increments traverses a full circle without being able to skip that arc.

**Below the cutoff, $n/m\to1$.** Now $j_k=o(n)$ for fixed $k=0,1,2$ by (6). Equation (7), the quantile bracket and (4) force $p_n(j_k)\sim p_m(k)$ for all three indices. Write $x=j_0\ge1$. If $x$ stays bounded along a subsequence, the mass ratio from $x$ to $j_1$ must be asymptotic to $m$. A single step gives at most $n/2$, while two steps already give order $n^2$. Thus $x\to\infty$.

Put $h=j_2-x$. The ratio from $x$ to $j_2$ is asymptotic to $m^2/2$. Each step has factor at least 2 eventually, so $h=O(\log m)$. In fact $h^2/x\to0$. For $x\ge\sqrt m$ this is immediate, and for $x<\sqrt m$ the factors are at least a positive constant times $\sqrt m$ since $j_2=x+O(\log m)$, so $h=O(1)$. Consequently for $0\le d\le h$,
$$
 \frac{p_n(x+d)}{p_n(x)}
 =(1+o(1))\left(\frac{n-x}{x+1}\right)^d,
$$
with logarithmic error $O(h^2/x)$. But $p_n(j_2)p_n(j_0)/p_n(j_1)^2$ must tend to $1/2$ by the corresponding three masses of $B_m$. The formula makes this ratio $1+o(1)$ times an integer power of a base tending to infinity, an impossibility.

Every sequence below $c_*-\eta$ has a subsequence in one of the two lower cases. This proves (5). $\square$

### A bound on the transition region

**Proposition 8.** There are constants $C_1,C_2>0$ such that for all sufficiently large $m$ and all $n>m$,
$$
 \begin{array}{ll}
 n\le c_*m-C_1m^{2/3}(\log m)^{1/3}
     &\Longrightarrow B_m\not\le_\wedge B_n,\\
 n\ge c_*m-\dfrac{\log m}{2I(1/3)}+C_2
     &\Longrightarrow B_m\le_\wedge B_n .
 \end{array}
 \tag{11}
$$
In particular the upper assertion holds already at $n=\lceil c_*m\rceil$. The bounds need not be optimal at second order.

**Proof.** Uniformly for $j/n$ in a fixed compact subinterval of $(0,1/2)$,
$$
 \frac{P_n(j)}{p_n(j)}=\frac{n-j}{n-2j}+O(1/n),
 \qquad
 \frac{p_n(j)}{P_n(j-1)}=\frac{n-2j}{j}+O(1/n).
 \tag{12}
$$
Indeed set $r=j/(n-j)$, bounded away from 1. In the backwards product for $p_n(j-\ell)/p_n(j)$ the factor at index $i$ is $(j-i)_+/(n-j+i+1)$, in $[0,r]$ and within $O((i+1)/n)$ of $r$. Telescoping the product gives an error $O(\ell^2r^{\ell-1}/n)$ from $r^\ell$, summable over $\ell\ge1$. Subtract the last mass and invert for the second identity.

*Upper assertion.* Otherwise we could find failures with $m\to\infty$ and
$$
 E=n-c_*m+\frac{\log m}{2I(1/3)}\longrightarrow+\infty.
$$
By (5) we may assume $n/m\to c_*$. The upper proof of Theorem 7 rules out $z_0=0$ by the central estimates and $0<z_0<1$ by strictness of the entropy ratio bound in this interval. Thus $k=o(m)$ and $j=j(k)\sim n/3$. Stirling and (12) give $P_n(j)\le Cn^{-1/2}\exp(-nI(1-2j/n))$, whereas $P_m(k)\ge 2^{-m}\binom{m}{k}$. The quantile bracket gives
$$
 n[I(1/3)-I(1-2j/n)]\ge
 E I(1/3)+\log\binom{m}{k}-O(1).
$$
Since $\binom{m}{k}\ge(m/k)^k$ for $k\ge1$ and $I'$ is bounded near $1/3$, this forces $(j-n/3)/(k+1)\to\infty$. But by (12)
$$
 \frac{p_n(j)}{P_n(j-1)}
 =1-\frac{3(j-n/3)}{j}+O(1/n)
 < 1-\frac{k}{m-k+1}\le\frac{p_m(k)}{P_m(k)}
$$
eventually, where the last inequality follows by geometric summation. This contradicts failure at $k$.

*Lower assertion.* Put $e_m=(\log m/m)^{1/3}$ and $K=\lfloor e_m^{-2}\rfloor$. If no constant sufficed, (5) would give a sequence of ordered pairs with $d=c_*-n/m\to0$ and $d/e_m\to\infty$. Let $L_N(i)=\log P_N(i)$, $j_k=j(k)$ and use the local mesh
$$
 D(j)=L_n(j)-L_n(j-1),\qquad D_k=D(j_k),\qquad
 X_k=\frac{L_n(j_k)-L_m(k)}{D_k}.
$$
The bracket gives $0\le X_k<1$. We work uniformly on $0\le k\le K$.

At $k=0$ the bracket and (6) give
$I(1-2j_0/n)=(m/n)\log2+O(\log m/m)$. The same bracket at $k\le K$ changes the right side by at most $O(K\log m/m)=O(e_m)$ because $\log(P_m(k)/P_m(0))=O(K\log m)$. The positive derivative of $I$ near $1/3$ implies $1/3-j_k/n$ is bounded above and below by positive constants times $d$. In this range (12) gives
$$
 D(j)=\log((n-j)/j)+O(1/n),\qquad
 D_k\ge\log2+c_0d
$$
for a fixed $c_0>0$. Since $p_n(j_k)\le p_m(k)\le P_m(k)$, it follows that
$$
 0\le X_k\le-\frac{\log(1-\exp(-D_k))}{D_k}\le1-c_1d             \tag{13}
$$
for some $c_1>0$. For the last inequality use the negative derivative at $\log2$ of the displayed smooth function, whose value there is 1.

For $1\le k\le K$, geometric summation gives
$L_m(k)-L_m(k-1)=\log(m/k)+O(K/m)$. Thus $j_k-j_{k-1}=O(\log m)$ by the bracket and the lower bound on $D$. Across this many steps $D$ varies by $O(\log m/m)$ by (12). Subtract the two identities defining $X_k,X_{k-1}$, replacing each intervening mesh by $D_k$. This gives
$$
 X_k-X_{k-1}=j_k-j_{k-1}-g_k+O(K/m+(\log m)^2/m),\qquad
 g_k=\frac{\log(m/k)}{D_k}.                                  \tag{14}
$$
The error is $o(e_m)$. On $\lceil K/16\rceil\le k\le K$ consecutive $g_k$ differ by at most $C/K$, since $D_{k+1}-D_k=O(\log m/m)$ and $(\log m)^2/m=o(1/K)$. Moreover
$$
 g_{\lceil K/16\rceil}-g_K\longrightarrow\frac{\log 16}{\log 2}=4.
$$
Indeed the difference between the endpoint meshes is $O(K\log m/m)$ by the same bound, and multiplying that error by $\log m$ still gives $o(1)$.

Set $\epsilon=c_1d/5$. Pick an integer $h$ strictly between the two endpoint values, at least $1/2$ from each. There is a consecutive run of at least $\epsilon K/(2C)$ indices with $h-2\epsilon\le g_k\le h-\epsilon$. To see this take the first crossing below $h-2\epsilon$ and the last preceding value above $h-\epsilon$ and omit both endpoints. The jump bound proves the claim since $\epsilon K\to\infty$. Throughout the run (14) makes the increment of $X_k$ an integer plus a quantity in $(\epsilon/2,3\epsilon)$. By (13), both endpoints lie in $[0,1-5\epsilon]$, so the integer must vanish. The total increase then exceeds 1 since $K\epsilon^2\to\infty$. This contradiction proves the strengthened lower bound. $\square$

## 6. Binomials with different success probabilities

The first-order cutoff and the transition bounds extend to differing biases. There is no need to assume that the larger sample uses the same coin.

Write $B_{m,p}=\operatorname{Bin}(m,p)$ and use natural logarithms. For $0<p<1$ put
$$
 A_p=-\log(1-p),\qquad
 J_p(u)=-\log(1-pu)+\frac{p(1-u)}{1-pu}\log(1-u)
 \quad(0\le u\le1),\qquad H_p=J_p(1/2).
$$
Take the continuous value $J_p(1)=A_p$. For the two oriented tails set
$$
 \mathcal T=\{(p,q),(1-p,1-q)\},\qquad
 C(p,q)=\max_{(r,s)\in\mathcal T} A_r/H_s .
$$

**Theorem 9.** For each $0<\delta<1/2$ there exist $m_0,K_1,K_2>0$ depending only on $\delta$ such that for all $p,q\in[\delta,1-\delta]$ and all integers $n>m\ge m_0$ we have
$$
\begin{array}{ll}
 n\le m C(p,q)-K_1m^{2/3}(\log m)^{1/3}
   &\Longrightarrow B_{m,p}\not\le_\wedge B_{n,q},\\
 n\ge \displaystyle\max_{(r,s)\in\mathcal T}
       \frac{mA_r-\tfrac12\log m}{H_s}+K_2
   &\Longrightarrow B_{m,p}\le_\wedge B_{n,q}.
\end{array}                                                     \tag{15}
$$
Both comparisons have the same meaning for the $\vee$ order. In particular, $C(p,q)$ is the sharp leading ratio. For identical success probabilities the more restrictive tail is the one with larger $r$. Indeed, for $p_2>p_1$ the derivative ratio $J_{p_2}'(u)/J_{p_1}'(u)$ is strictly increasing in $u$, so $A_{p_2}/H_{p_2}>A_{p_1}/H_{p_1}$. The least leading ratio among identical coins is therefore attained by the fair coin.

**Proof.** In a chosen orientation $(r,s)$ write $b_{N,r},F_{N,r}$ for the point masses and lower cumulative probabilities. Reflection of the integer supports replaces $r,s$ by $1-r,1-s$ and preserves open overlaps. We use the coordinate
$$
 x=\frac{k}{N}=\frac{r(1-u)}{1-ru},\qquad
 u=1-\frac{(1-r)x}{r(1-x)}
$$
on the left of the mean. Thus the Bernoulli relative entropy at $x$ with respect to $r$ is $J_r(u)$. In particular
$$
 J_r'(u)=\frac{r(1-r)(-\log(1-u))}{(1-ru)^2},\qquad
 \frac{d}{du}J_s\left(\frac{u}{1+u}\right)
 =\frac{s(1-s)\log(1+u)}{(1+(1-s)u)^2}.
$$
The derivative ratio is strictly increasing. Indeed $(-\log(1-u))/u$ increases and $\log(1+u)/u$ decreases, by integrating the functions $1/(1\mp tu)$ for $0<t<1$. Taking a weighted average of the derivative ratio from zero to $u$ shows that
$$
 \frac{r(1-r)}{s(1-s)}
 <\frac{J_r(u)}{J_s(u/(1+u))}
 \le \frac{A_r}{H_s}\qquad(0<u\le1),                           \tag{16}
$$
with strict upper inequality away from $1$. Also $C(p,q)>1$, since one of the two orientations has $r\ge s$ and $A_s>H_s$.

We record the estimates used in passing from the fair case. Uniformly on this compact set of biases,
$$
 -\log F_{N,r}(k)=N J_r(u)+O(\log (N+1)).
$$
If $Nu^2\to\infty$ then $b_{N,r}(k)/F_{N,r}(k)\sim u$. If also $u\to0$ then
$$
 -\log F_{N,r}(k)=N J_r(u)+\log(\sqrt N u)+O(1)
 \sim Nr(1-r)u^2/2.
$$
These follow as in (6)–(8). The exact backward factors $(1-r)(k-i)/(r(N-k+i+1))$ are bounded above by $1-u$ and, in the small-$u$ regime, equal $1-u+o(u)$ for $i=O(1/u)$. Stirling's formula is uniform near the mean. In the central limit argument one can use the Berry–Esseen bound, which is uniform here since the variance per trial is bounded below.

**First-order sufficiency.** Pass to any sequence with biases converging inside the prescribed interval and with $n/m$ tending to a finite $c$ at least the limiting cutoff. Suppose some open pair of atom intervals overlaps but the target mass is larger. Reflect if necessary to take the source index $k\le mr$, and take subsequences. If $(mr-k)/\sqrt{mr(1-r)}$ stays bounded then the target index has the same limiting standardized deviation along a convergent subsequence. This follows by choosing a rank in the open overlap and using the central limit theorem for both laws, since each maximal mass tends to zero. The local estimate by Stirling gives the limiting mass ratio
$$
 \sqrt{\frac{r(1-r)}{c\,s(1-s)}}<1,
$$
where $r,s$ in this limit denote the limiting biases. This contradicts failure by (16).

Otherwise pass to a subsequence with the standardized deviation tending to infinity. The target index $j$ is then also more than a diverging number of standard deviations below its mean. Let $u,v$ be the two tail coordinates. We may take $j$ to be the last overlapping target index
$$
 j=\min\{i:F_{n,s}(i)\ge F_{m,r}(k)\}
$$
because target masses increase up to this index. In fact $F_{m,r}(k)\to0$, so even this last index has the asserted deviation. Also $j\ge1$ eventually since $c\ge A_r/H_s>A_r/A_s$. If $u\to u_0>0$, the bracket gives $J_r(u_0)=cJ_s(v_0)$ at any limit $v_0$ of $v$, with $0<v_0<1$. Consequently the limit superior of the mass ratio is at most $v_0/((1-v_0)u_0)$ as in (9). This is strictly below one by (16) unless $u_0=1$ and $c=A_r/H_s$. If $u\to0$ then $v\to0$ and the moderate-deviation estimate gives $n s(1-s)v^2\sim mr(1-r)u^2$. The same mass-ratio bound reduces to $v/u$ asymptotically, again strictly below one in the limit.

Thus every possible failure at or above the limiting cutoff is in the endpoint regime $k=o(m)$ and $j/n-s/(2-s)\to0$ of an extremal tail. In particular comparison holds uniformly on bounded ratio intervals separated above the cutoff. To cover unbounded ratios, take an integer $L$ larger than the maximum of $C$ over the compact square plus one. While the remaining ratio exceeds $L^2$, increase the smaller index by a factor $L$ keeping its bias fixed, then use the desired target bias on the last step. The final ratio lies in $[L,L^2]$. Transitivity of the mass test gives the result.

**First-order necessity.** Suppose that comparison holds while $n/m$ tends to $c$ strictly below the limiting cutoff. Choose the maximizing orientation and pass to convergent subsequences of the biases. Write $r_m,s_m$ for the actual oriented biases and $r,s$ for their limits in limiting formulas. In finite formulas with subscripts suppressed retain the actual values. First-atom comparison implies $n A_s\ge m A_r$ exactly. If $c>A_r/A_s$ at the limit, take for each fixed $k$ the last overlapping index $j_k$. Its limiting fraction $\tau$ lies strictly between zero and $s/(2-s)$ by the entropy estimate. Here the limit of the forward ratio for the target is
$$
 R=\frac{s(1-\tau)}{(1-s)\tau}>2 .
$$
Apply the proof of (10) with $R_m=s_m(n-j_0)/((1-s_m)(j_0+1))$ and with $m$ inside the logarithm replaced by $mr_m/(1-r_m)$. In particular the phase uses $\log_{R_m}(mr_m/(1-r_m))$ modulo one before passing to any limit. This substitution follows from
$F_{m,r}(k)/F_{m,r}(0)\sim(mr/(1-r))^k/k!$.
The excluded arc has the same positive length, so the same run argument contradicts comparison.

If $c=A_r/A_s$, the indices $j_k$ for $k=0,1,2$ are $o(n)$. Their masses are asymptotic to the three corresponding source masses by the bracket, the comparison and the tail-to-mass estimate. As before put $x=j_0$. If $x$ remains bounded, take a subsequence on which it is constant. Both successive target index differences must equal one, since each required mass ratio has order $m$ and already two steps from a bounded index have order $n^2$. The ratio of the second mass ratio to the first tends to $(x+1)/(x+2)$ on the target side and to $1/2$ on the source side. Hence $x=0$. The bracket and comparison give $F_{m,r}(0)\le F_{n,s}(0)\le F_{m,r}(0)$, so $m A_r=n A_s=:a>0$. But
$$
 n\big(e^{a/n}-1\big)<m\big(e^{a/m}-1\big)
$$
by strict convexity of the exponential and $n>m$. These are exactly the first forward mass ratios. It follows that $F_{n,s}(1)<F_{m,r}(1)$, contradicting $j_1=1$. If $x\to\infty$, the same three-mass argument as for $n/m\to1$ above applies with divergent base $s(n-x)/((1-s)(x+1))$. The factors $r/(1-r)$ cancel from the second ratio, whose required limit remains $1/2$. This proves first-order necessity.

**Transition bounds.** We detail the changes in (11)–(14) to keep track of uniformity. In a fixed compact neighborhood of $j/n=s/(2-s)$ lying strictly between zero and $s$, the geometric summation proof of (12) gives, with $v$ the target coordinate,
$$
 \frac{b_{n,s}(j)}{F_{n,s}(j-1)}
 =\frac{v}{1-v}+O(n^{-1})
 =1-\frac{(2-s)j-ns}{(1-s)j}+O(n^{-1}).
$$
All constants are uniform since the backward ratio is near $1/2$. For failures by an unbounded additive amount above the upper bound of (15), the first-order argument leaves only $k=o(m)$, $j/n-s/(2-s)\to0$. Stirling and the bracket imply
$$
 n[H_s-J_s(v)]\ge
 nH_s-mA_r+\tfrac12\log m+\log\binom mk+k\log(r/(1-r))-O(1).
$$
The first three terms together tend to $+\infty$. For $k\ge1$ the remaining binomial expression divided by $k$ also tends to $+\infty$. Hence $(j-ns/(2-s))/(k+1)\to+\infty$ by the bounded derivative in $j/n$. The target ratio displayed above becomes strictly smaller than
$1-(1-r)k/(r(m-k+1))\le b_{m,r}(k)/F_{m,r}(k)$, giving the contradiction.

For the lower bound take the maximizing orientation, $d=A_r/H_s-n/m$ and $e_m,K$ as in Proposition 8. Along any putative sequence with $d/e_m\to\infty$ and comparison, first-order necessity gives $d\to0$. For $k\le K$ the logarithm of the source cumulative probability differs from $-mA_r$ by $O(K\log m)$ uniformly. Hence $s/(2-s)-j_k/n$ is between positive constant multiples of $d$ by the bracket and the nonvanishing derivative of the entropy at this point. More precisely, put $a(s)=s/(2-s)$ and $I_s(z)=z\log(z/s)+(1-z)\log((1-z)/(1-s))$. Since $I_s'(a(s))=-\log 2$ and the curve stays uniformly in the interior,
$$
 a(s)-j_k/n=(m/n)H_s d/\log2+O(e_m+d^2).
$$
With $L_n$ the target log CDF and $L_m$ the source log CDF, the mesh satisfies
$$
 D(j)=\log\frac{s(n-j)}{(1-s)j}+O(1/n),\qquad D_k\ge\log2+c_0 d .
$$
Thus (13) is unchanged. The source log increment is $\log(mr/((1-r)k))+O(K/m)$. Use this leading term in the numerator of $g_k$ in (14). It changes by exactly the same amount from one $k$ to the next as before. The mesh bound, the limiting endpoint difference $4$ and the contradiction from a run of small increments therefore all hold uniformly. This proves (15). $\square$

### Two consequences of the corrected maximum

Keep the notation of Theorem 9. Write
$$
B_{r,s}(m)=\frac{mA_r-\tfrac12\log m}{H_s},\qquad
U_m(p,q)=\max\{B_{p,q}(m),B_{1-p,1-q}(m)\}.
$$

### Global minimum

The fair pair uniquely minimizes $C$ over all pairs, including unequal coins. Indeed,
$$
H_s=-\log(1-s/2)-\frac{s\log2}{2-s},
\quad H_s''=\frac{2-s-4\log2}{(2-s)^3}<0 .
$$
Since $A$ is strictly convex and $H$ strictly concave,
$$
 C(p,q)\ge \frac{A_p+A_{1-p}}{H_q+H_{1-q}}
 \ge \frac{2A_{1/2}}{2H_{1/2}} .
$$
Equality in the second step requires $p=q=1/2$.

### The uniform upper bound is sharp to bounded additive error

For each $0<\delta<1/2$ one can fix $q$ and choose $p_m$ in $[\delta,1-\delta]$ and integers $n>m$ so that comparison fails and
$$
0<U_m(p_m,q)-n=O(1),\qquad n-B_{p_m,q}(m)\to+\infty,
\qquad C(p_m,q)=A_{p_m}/H_q>A_{1-p_m}/H_{1-q}.
$$
In particular one cannot apply the logarithmic correction to just the unique leading maximizer, even with an arbitrary fixed additive allowance. This concerns the uniform upper envelope with a moving bias. It makes no assertion about the width of the transition at any fixed pair.

**Construction.** Take $q<1/2$ sufficiently close to $1/2$, put $s=1-q$, and note $H_s>H_q$ since $H'_{1/2}>0$. There is a unique $p_*$ with
$$
 C_*:=A_{p_*}/H_q=A_{1-p_*}/H_s
$$
by strict opposing monotonicity in $p_*$. As $q\to1/2$, $p_*\to1/2$ by continuity. Choose $q$ so both $p_*,q$ are interior to the allowed interval and $2\pi C_* x(1-x)>1$ for $x=s/(2-s)$, possible by the fair case.

For a sufficiently large fixed $D>0$, set
$$
 n=\left\lfloor mC_*-\frac{\log m}{2H_s}-D\right\rfloor,
 \qquad j=\lfloor nx\rfloor,\quad \theta=nx-j.
$$
Write $b=b_{n,s}(j)$ and $F=F_{n,s}(j-1)$. The first backward ratio is $(1-s)j/[s(n-j+1)]<1/2$, and all later ones are smaller, so $F<b$ strictly. Define $p_m^m=(F+b)/2$. In the reflected orientation the first source mass is exactly $p_m^m$. It ends strictly inside the target interval at $j$, and that target mass is larger. Thus comparison fails.

At this interior pivot, the geometric estimate in §6 gives $F/b=1+O(1/n)$. The entropy derivative in the fraction $j/n$ at $x$ is $-\log2$. Stirling therefore gives
$$
 m\log p_m=-nH_s-\theta\log2-\tfrac12\log(2\pi n x(1-x))+o(1).
$$
Let $D_m=mC_*-(\log m)/(2H_s)-n\in[D,D+1)$. Since $\log p_*=-C_* H_s$,
$$
 m\log(p_m/p_*)=D_m H_s-\theta\log2-\tfrac12\log(2\pi C_* x(1-x))+o(1).
$$
Choosing $DH_s>\log2+\tfrac12\log(2\pi C_* x(1-x))+1$ yields $p_m>p_*$ eventually and $p_m=p_*+O(1/m)$. This makes $(p_m,q)$ the unique leading maximizer. But
$$
 n-B_{p_m,q}(m)=\left(\frac1{2H_q}-\frac1{2H_s}\right)\log m+O(1)\to+\infty,
$$
while
$$
 B_{1-p_m,s}(m)-n=\frac{\theta\log2+\tfrac12\log(2\pi C_*x(1-x))}{H_s}+o(1).
$$
The latter stays bounded and strictly positive, proving the assertion.

### Finite examples with the two different maximizers

Both examples below have a unique failing overlap, at the last source atom. The displayed logarithmic thresholds are approximate. The order comparisons use only integers and rational arithmetic in [biased.py](biased.py).

* $m=64$, $p=396767/10^6$, $q=1/6$. The leading quantities $mA_r/H_s$ in direct and reflected order are approximately $1347.984$ and $1347.918$. Their corrected values are $1261.333$ and $1300.541$. At $n=1286$ the sole failing pair is $(64,366)$. The comparisons at $1287$ and $1301$ pass.
* $m=32$, $p=15059/40000$, $q=1/10$. Leading quantities are approximately $1020.515$ and $1017.721$, with corrected values $903.523$ and $961.307$. At $n=944$ the sole failing pair is $(32,170)$. The comparisons at $945$ and $962$ pass.

These rational examples illustrate the tail switch. The construction above establishes the unbounded discrepancy.

## 7. The optimal uniform additive term on the upper side

We sharpen (15) using the endpoint localization proved in §6. All biases may depend on the sample size. No conclusion for the best additive term at fixed biases is needed.

Fix $0<\delta<1/2$, let $S=[\delta,1-\delta]$, and define
$$
 B_m(r,s)=\frac{mA_r-\tfrac12\log m}{H_s},\qquad
 U_m(p,q)=\max\{B_m(p,q),B_m(1-p,1-q)\}.
$$
We use $B_m(r,s)=B_{r,s}(m)$ interchangeably. For each $s\in S$ let $r_*(s)$ solve
$$
 C_0(s):=\frac{A_{r_*}}{H_s}=\frac{A_{1-r_*}}{H_{1-s}} .
$$
This is the unique minimizer of $C(r,s)$ in $r$, by opposite strict monotonicities. It depends continuously on $s$. It lies in the interior of $S$ because at $r=1/2$ it is either the solution or the solution lies strictly between $1/2$ and $s$. To see the latter statement, use $A_s/H_s$ increasing in $s$ as in Theorem 9, and $H_s<H_{1-s}$ for $s<1/2$.

Put $x=s/(2-s)$ and define
$$
 G(s)=\frac{(1+x)\log2-\tfrac12\log(2\pi C_0(s)x(1-x))}{H_s}.
$$
**Theorem 10.** Let $M_m$ be the supremum of $n-U_m(p,q)$ over $p,q\in S$ and integers $n>m$ **failing** comparison. Then
$$
 \lim_{m\to\infty} M_m=\max_{s\in S} G(s)<-5.
$$
Consequently $n\ge U_m(p,q)-5$ already suffices uniformly for all sufficiently large $m$. This identifies the supremal additive displacement of failures when both biases range over the compact square. It does not imply monotonicity in $n$.

### Preliminary sign

For $0<s<1/2$, put $w=(2-s)/(1+s)\in(1,2)$. Directly,
$$
 H_{1-s}-H_s=\log w-\frac{2\log2}{3}(w-1/w).
$$
The quotient $\log w/(w-1/w)$ strictly decreases for $w>1$ since $t/\sinh t$ decreases for $t>0$. Its value at $2$ is $2\log2/3$. This proves the sign used above.

### The last possible target index

Write $b(j)=b_{n,s}(j)$ and $F(j)=F_{n,s}(j)$. Uniformly for $s\in S$ and bounded $t=j-nx$,
$$
 \frac{F(j-1)}{b(j)}
 =1+\frac{2(t-1-x)}{nx(1-x)}+o(1/n).                       \tag{A}
$$
Indeed the backward factors $\rho_i=(1-s)(j-i)_+/[s(n-j+i+1)]$ equal
$$
 \tfrac12\left(1+\frac{t-x-i}{nx(1-x)}+O_i(n^{-2})\right)
$$
for each fixed $i$. All factors are at most a constant $a<1$ eventually, and $n|\rho_i-1/2|\le C(1+i)$, including after truncation. Telescoping bounds $n$ times the absolute difference of the product of $\ell$ factors from $2^{-\ell}$ by $C\ell^2 a^{\ell-1}$. Hence the first-order expansion sums uniformly. Both $\sum_{\ell\ge1}\ell 2^{-\ell}$ and $\sum_{\ell\ge1}\binom{\ell}{2}2^{-\ell}$ equal 2, proving (A).

### Upper bound

Take a sequence of failures with $n-U_m$ bounded below, since sequences tending to $-\infty$ are irrelevant. By (15) it is also bounded above. Pass to convergent subsequences and reflect as in §6. Thus $n/m\to c=C(r_0,s_0)$, where $r_0,s_0$ denote the limiting oriented biases. The actual oriented biases are denoted by $r,s$. The localization in §6 leaves $k=o(m)$, $j/n-x\to0$ and $c=A_{r_0}/H_{s_0}$. If $k\ge1$ along a subsequence, the same Stirling bound in §6 forces $(j-nx)/(k+1)\to+\infty$, since $nH_s-mA_r+\tfrac12\log m$ is bounded below and $k^{-1}\log\binom mk+\log(r/(1-r))\to+\infty$. The mass inequality then contradicts failure exactly as in §6.

So $k=0$ eventually and $F(j-1)<e^{-mA_r}<b(j)$. The same Stirling bound gives $t=j-nx$ bounded below. The $O(1/n)$ ratio estimate of §6 and $b(j)>F(j-1)$ bound it above. By (A), $t\le1+x+o(1)$. Since $F(j-1)/b(j)=1+O(1/n)$, the logarithm of the source mass differs from $\log b(j)$ by $O(1/n)$. Stirling at bounded displacement, using $I_s'(x)=-\log2$, now yields
$$
 n-U_m\le n-B_m(r,s)
 =\frac{t\log2-\tfrac12\log(2\pi(n/m)x(1-x))}{H_s}+o(1).
$$
As $c\ge C_0(s_0)$, the upper limit is at most $G(s_0)$.

### Attainment in the limit

Fix any interior $s\in S$, put $r_*=r_*(s)$, $x=s/(2-s)$ and fix $\epsilon>0$. Set
$$
 t=1+x-\epsilon,\quad n=\lceil m C_0(s)\rceil,\quad
 j=\lfloor nx\rfloor,\quad x_m=(j-t)/n,\quad s_m=2x_m/(1+x_m).
$$
Then $s_m=s+O(1/n)$ is interior eventually and $j-nx_m=t$. By (A) the target with bias $s_m$ satisfies $F(j-1)<b(j)$ for every sufficiently large $m$. Choose $r_m$ exactly by
$$
 (1-r_m)^m=\tfrac12(F(j-1)+b(j)).
$$
The first source atom overlaps target $j$ and is strictly smaller. The same Stirling expansion gives
$$
 mA_{r_m}=nH_{s_m}+\tfrac12\log m+O(1)=mA_{r_*}+\tfrac12\log m+O(1).
$$
Thus $r_m\to r_*$ from above and is eventually interior. The other corrected expression satisfies
$$
 B_m(1-r_m,1-s_m)\le m C_0(s)-\frac{\log m}{2H_{1-s_m}}+O(1),
$$
whereas $B_m(r_m,s_m)=n+O(1)$. Hence the latter attains the corrected maximum, and $n-U_m\to G(s)-\epsilon\log2/H_s$. First let $\epsilon\downarrow0$, then take the supremum over interior $s$, using continuity at the endpoints.

### A simple numerical bound valid on every compact square

Let $y=s(1-s)$ and $z=1+x=2/(2-s)$. Then
$$
 H_s+H_{1-s}=-\log(1+y/2)+\frac{3y\log2}{2+y}
 \le\frac{(3\log2-1)y}{2}.
$$
Here $\log(1+y/2)\ge y/(2+y)$. Since $C_0(s)(H_s+H_{1-s})=A_{r_*}+A_{1-r_*}\ge2\log2$ and $x(1-x)=yz^2/2$,
$$
 2\pi C_0(s)x(1-x)\ge \frac{4\pi\log2}{3\log2-1}z^2>8z^2\ge 2\cdot 4^z .
$$
The last inequality follows from $2^{z-1}\le z$ on $[1,2]$ by convexity. Thus $G(s)<-\log2/(2H_s)<-5$, using $\max H_s=\log2-1-\log(\log2)<0.061$ by differentiation.

### Finite check of the sign in (A)

The function `pivot()` in [biased.py](biased.py) uses $x=1/3$ in the limit, $j=\lfloor n/3\rfloor$, and $t=4/3\pm1/10$. For $(m,n)=(24,294),(64,784),(96,1175)$ it constructs the corresponding rational $s_m$ on both sides. On the minus side the given rational source bias puts its first mass strictly between $F(j-1)$ and $b(j)$, and the only failing pair is $(0,j)$. On the plus side $F(j-1)>b(j)$, precluding that first-atom witness. These are checks of signs and exact overlaps, independent of logarithmic approximations.

### The exact maximizing bias and finite correction

**Theorem 11.** Use $L=\log 2$, $S=[\delta,1-\delta]$, $x=s/(2-s)$, $y=s(1-s)$, $h=H_s$, $k=H_{1-s}$ and $c=C_0(s)$. Define
$$
 a=e^{-ch}=1-r_*(s),\qquad b=e^{-ck}=r_*(s),\qquad W=ah+bk.
$$
Thus $c$ is the unique positive solution of $e^{-ch}+e^{-ck}=1$. There is a universal $\sigma$ with
$$
 0.626728181349<\sigma<0.626728181350,
 \qquad -8.300335706151<G(\sigma)<-8.300335706150 .
$$
The unique maximizer on $S$ is $s_\delta=\min(1-\delta,\sigma)$. In fact, with all functions in the coefficient evaluated at $s_\delta$,
$$
 \boxed{M_m=G(s_\delta)+\frac{1}{4chW}\frac{\log m}{m}
                    +O_\delta(m^{-1}).}                                      \tag{17}
$$
For a fixed square and a constant $d$, the condition $n\ge U_m+d$ suffices for every sufficiently large $m$ and every allowed pair precisely when $d>G(s_\delta)$. The counterexamples at equality use moving biases. This says nothing about monotonicity in $n$ or about the optimal shift for fixed biases.

### Removing the maximization

Set $D=yc$ and $f=\log(\pi D/4)$. Since $h=\log(1+x)-xL$ and $x(1-x)=y(1+x)^2/2$, the exact simplification is
$$
 G(s)=-1-\frac{f(s)}{2h}.                                                       \tag{18}
$$
Both $D$ and $f$ are symmetric about $1/2$. The bound on the sum of the two $H$ values above gives $D\ge4L/(3L-1)>5/2$ and $f>L$. Hence $G(s)<G(1-s)$ for $s<1/2$. It remains to minimize $f/h$ on the right half.

Here is a uniform curvature bound. The integral of $J_s'$ in §6 gives
$$
 d(s)=\frac{H_s}{s(1-s)}=\int_0^{1/2}\frac{-\log(1-u)}{(1-su)^2}\,du.
$$
This extends smoothly and positively to $[0,1]$. Write $g_1=\log d(s)$, $g_2=\log d(1-s)$, $T_i=D e^{g_i}$ and $w_i=T_i e^{-T_i}/\sum_j T_j e^{-T_j}$. The equation $\sum_i e^{-T_i}=1$ also extends $D$ smoothly to both endpoints. Differentiating twice gives
$$
 f'=-\sum_i w_i g_i',\qquad
 f''=\sum_i w_i\big[(T_i-1)(f'+g_i')^2-g_i''\big].
$$
Under the normalized integral for $d(s)$ put $v=u/(1-su)$. Then $0\le v\le1/(2-s)\le1$, $g_1'=2\mathbb E v$ and
$$
 g_1''=6\mathbb E v^2-4(\mathbb E v)^2\le9/4 .
$$
The same second derivative bound holds for $g_2$. The two slopes differ by at most $2/(2-s)+2/(1+s)\le3$. Their weighted variance is at most $9/4$. Since $T_i\ge Dd(0)=D(1-L)/2>3/8$, this proves $f''\ge-117/32$.

For $1/2\le s<1$, $-h''=(4L-2+s)/(2-s)^3>3/8$ and $h<1/16$. Consequently
$$
 T(s):=hf'-fh',\qquad
 T'=hf''-fh''> -117/512+3L/8>0 .
$$
At $1/2$ we have $f'=0$, $h'>0$, so $T<0$. At $1$ its continuous extension is $f(1)(2L-1)>0$. Its sole zero on this half is $\sigma$. Since $G'=-T/(2h^2)$, the maximizer and clipping rule follow. In particular $G''(\sigma)<0$.

For numerical evaluation one may use
$$
 f'=\frac1s-\frac1{1-s}-\frac{a H'(s)-b H'(1-s)}{W}.
$$
The [rational certificate](peak.py) brackets $c$ at each of the two rational endpoints above by checking the signs of $e^{-ch}+e^{-ck}-1$. It encloses $T$ there respectively in $(-3.58,-3.57)10^{-13}$ and $(6.45,6.46)10^{-14}$. On the intervening interval $h>0.059$. Monotonicity of $T$ bounds the variation of $G$ from its left endpoint by less than $6\cdot10^{-23}$, giving the displayed value enclosure.

### Why the limiting constant is excluded

We prove (17). All error bounds here are for a fixed square. In the upper bound we can restrict to failures with $n-U_m\ge-K$ for a fixed $K>|G(s_\delta)|+1$. The localization above then applies uniformly.

**Second-order control of the pivot.** For bounded $t=j-nx$ one can strengthen the remainder in (A) to $O(n^{-2})$. For every $i\ge0$ the truncated factor satisfies
$$
 \rho_i=\tfrac12+\frac{t-x-i}{2nx(1-x)}
             +O\big((1+i)^2/n^2\big),
 \qquad |\rho_i-1/2|\le C(1+i)/n .
$$
For $i\le j$ this follows by keeping the exact denominator factor $1+(i+1-t)/(n(1-x))$ in the linear increment before expanding it. For $i>j$ use $i\gtrsim n$. Interpolate the product of $\ell$ factors along the segment from all $1/2$ to the $\rho_i$. Each factor is bounded by a common $\alpha<1$. For $\ell\ge2$ the second derivative along the segment is bounded by $C\ell^4\alpha^{\ell-2}/n^2$. The errors in replacing the first derivative at zero by its linear approximation sum to $O(\ell^3 2^{1-\ell}/n^2)$ per product. Both series converge, proving
$$
 F(j-1)/b_{n,s}(j)=1+\frac{2(t-1-x)}{nx(1-x)}+O(n^{-2}).
$$
Thus failure entails $t\le1+x+O(1/n)$. With the strict bracket above, uniform Stirling and Taylor expansion at $x$ give
$$
 n-B_m(r,s)=\frac{tL-\tfrac12\log(2\pi(n/m)x(1-x))}{h}+O(m^{-1}).
                                                                         \tag{19}
$$
Here $n\asymp m$, the log source mass differs from the log target mass by $O(1/n)$, and the derivative of Bernoulli relative entropy in its first argument is $-L$ at $x$.

**Minimum corrected threshold.** For fixed $s$ let $V_m(s)=\min_{r\in S}U_m(r,s)$. For large $m$ the opposite corrected branches cross in the interior, uniformly because $r_*(S)$ is a compact subset of the interior. Equating them and summing $r$ and $1-r$ yields
$$
 e^{-h V_m/m}+e^{-k V_m/m}=e^{(\log m)/(2m)}.
$$
The left side as a function of $V_m/m$ has derivative $-W$ at $c$, uniformly bounded away from zero. Hence
$$
 V_m(s)=mc-\lambda(s)\log m+O((\log m)^2/m),\qquad \lambda=1/(2W).
                                                                         \tag{20}
$$

**Upper bound.** As $n\ge V_m(s)-K$, (19) and (20) imply
$$
 n-U_m\le G(s)+\frac{\log(c/(n/m))}{2h}+O(m^{-1})
 \le G(s)+P(s)\frac{\log m}{m}+O(m^{-1}),\qquad P=\frac{\lambda}{2ch}.
$$
For some $\eta_\delta>0$ one has $G(s_\delta)-G(s)\ge\eta_\delta(s-s_\delta)^2$ on $S$. Locally this follows from the strictly negative second derivative at $\sigma$, or the positive slope at a clipped endpoint strictly below $\sigma$. Away from the maximum use compactness and uniqueness. Since $P$ is Lipschitz on $S$, completing the square costs only $O((\log m/m)^2)$ in replacing $s$ by $s_\delta$ on the right.

**Matching failures for every sufficiently large $m$.** Fix $s=s_\delta>1/2$. For all sufficiently large $m$, $V_m$ increases on the right half of $S$. Indeed, for any fixed $u>0$, $e^{-uH_s}+e^{-uH_{1-s}}$ is symmetric and strictly convex in $s$ by strict concavity of $H$. It increases for $s>1/2$ and decreases in $u$, so its positive level solution $u=V_m/m$ increases there. Set
$$
 n=\lceil V_m(s)\rceil,\qquad j=\lfloor nx\rfloor,\qquad
 x_m=\frac{j-1+R/n}{n+1},\qquad s_m=\frac{2x_m}{1+x_m}.
$$
For any integer $1\le R<n$, $0<x-x_m<3/n$ and $0<s-s_m<6/n$. Eventually $1/2<s_m<s$ even at a clipped maximum, and $n\ge V_m(s_m)$ with $n>m$. Choose the first such $R$ giving $F_{n,s_m}(j-1)<b_{n,s_m}(j)$. This search succeeds with $R=O(1)$. Indeed $j-nx_m=1+x_m-R/n$, so the strengthened pivot estimate gives a leading increment $-2R/(n^2 x_m(1-x_m))$ over one. Its $O(n^{-2})$ error constant may be taken for $|t|\le2$, independently of $R$. A sufficiently large fixed integer therefore works for every sufficiently large $m$.

Define $(1-r_m)^m$ as the midpoint of these two target quantities. This produces an open failing overlap. Formula (19) applies directly to the midpoint and gives $r_m\to r_*(s)$, hence $r_m\in S$ eventually. Because $s_m=s+O(1/m)$ and $j-nx_m=1+x_m+O(1/m)$,
$$
 n-B_m(r_m,s_m)
 =G(s)+\frac{\log(c/(n/m))}{2h}+O(m^{-1})
 =G(s)+P(s)\frac{\log m}{m}+O(m^{-1}).
$$
The limit is negative, so $B_m(r_m,s_m)>n\ge V_m(s_m)$. Since this branch increases with $r$, the chosen $r_m$ lies to the right of the crossing in (20), where this branch realizes $U_m$. This proves the lower bound in (17), including strict failures above $G(s_\delta)$ since $P(s_\delta)>0$.

### An explicit pivot

Here $x$ denotes the perturbed $x_m$, $q=x(1-x)$ and $t=1+x-R/n$ for fixed $R$. Expanding $\rho_i=(1-s_m)(j-i)_+/[s_m(n-j+i+1)]$ for $i\le j$ and using $i\gtrsim n$ for $i>j$ gives
$$
 2\rho_i=1+\frac{1-i}{nq}
 +\frac1{n^2}\left[-\frac Rq-\frac{(1-i)(i-x)}{q(1-x)}\right]
 +O((1+i)^3/n^3).
$$
The same truncation argument applies. In the interpolation of $\prod_{i<\ell}\rho_i$ the third derivative is bounded by $C\ell^6\alpha^{\ell-3}/n^3$ for $\ell\ge3$. Replacing single changes through second order and paired changes through first order in each factor costs a polynomial in $\ell$ times $2^{-\ell}/n^3$, summable in $\ell$, by the factor bounds. Summing the products, each single index $i$ carries weight $2^{-i}$ and each pair $i<j$ carries $2^{-j}$. The moments of $2^{-i}$ for degrees zero through three are $2,2,6,26$. Thus the linear sum vanishes, $\sum_i2^{-i}(1-i)(i-x)=-4$, and $\sum_{i<j}2^{-j}(1-i)(1-j)=4$. Consequently
$$
 \frac{F(j-1)}{b_{n,s_m}(j)}
 =1+\frac{4(1+x)-2Rq}{n^2q^2}+O(n^{-3}).
$$
Eventually $1/3<x<1/2$ since $1/2<s_\delta\le\sigma<2/3$. For $R=13$, the concave quadratic $13x(1-x)-2(1+x)$ is at least $2/9$ on this interval by its endpoint values. Thus $R=13$ works eventually without a search.

## 8. Proof coverage and reproduction

The [Lean file](../../lean/Dispersion.lean) contains three independent parts. The rigidity theorem in §1 is proved for families equipped with the inverse-CDF equivalence and the small-perturbation property. The construction that checks these hypotheses for the laws in question is written above. The finite examples in §2 are checked on their actual cuts, masses and gaps, including both readings and failure on nested ranges. The general tail obstruction in §4 is proved for sequences with the stated tail hypotheses. Their verification for the Poisson family is a separate analytic argument. The limit, geometric classification, and binomial results are written proofs.

The following scripts use only the Python standard library. Run them in the directory containing this file.

* [verify.py](verify.py) checks the examples, the finite adjustment criterion, the geometric grid, and the symmetric binomial tests.
* [biased.py](biased.py) compares two exact overlap implementations, checks equal cuts and perturbations, and treats the unequal-bias examples and signs at the pivot.
* [peak.py](peak.py) certifies the bounds on the maximizer and value in Theorem 11. It uses rational enclosures, outward rounding, the power series for twice the inverse hyperbolic tangent, alternating exponential sums and Machin's formula for $\pi$. It also uses integer binomial coefficients and binary searches to verify the finite examples independently.

These finite tests illustrate the asymptotic conclusions. The uniformity in $m,p,q$ comes from the proofs in §§5–7.
