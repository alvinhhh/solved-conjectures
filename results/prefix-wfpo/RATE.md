# Exact worst common improvement for sequential Phragmén

In a finite approval election with at least one voter, let $A_i$ be voter $i$'s approval set. For a committee $W$ of size $k$ and a fractional committee $x$ with $0\le x_c\le 1$ and $\sum_c x_c=k$, write
$$
 G(W,x)=\min_i\left(\sum_{c\in A_i}x_c-|A_i\cap W|\right).
$$
An integral committee is identified with its indicator vector. A prefix is weakly Pareto optimal if it admits no integral challenger with strictly positive common improvement.

**Theorem.** Fix an integer $d\ge 1$. If each voter approves at most $d$ candidates, every prefix $W$ of every run of sequential Phragmén satisfies
$$
 G(W,x)<d/3
$$
for every fractional committee of the same size. The largest possible common improvement for integral committees is exactly
$$
 \left\lfloor\frac{d-1}{3}\right\rfloor .
$$
The maximum can be forced at the same prefix size for every tie policy on one finite equal-voter profile. Thus the coefficient $1/3$ is optimal even for integral comparisons in the limit of long ballots.

[Becker and Frank, Proposition 3](https://arxiv.org/pdf/2612.35194v1#page=12) already give examples for arbitrary positive integer improvement $s$, independent of tie decisions, with up to $9s+2$ approvals per voter. We determine the minimum possible maximum ballot length, $3s+1$. We do not minimize the electorate or the committee size. The result describes this particular voting rule. Whether there always exists some ranking satisfying prefix-PJR and prefix-wPO remains a separate question in [their §7](https://arxiv.org/pdf/2612.35194v1#page=19). For lengths at most three, the [short-ballot argument](SHORT.md) gives stronger fractional bounds and an explicit example at length four.

The gain measure follows [Becker and Frank, Corollary 2](https://arxiv.org/pdf/2612.35194v1#page=11) for Minimax-Coverage and [Becker et al., Definition 2](https://arxiv.org/pdf/2606.11160v2#page=5) on weak fractional efficiency. [Lackner and Skowron, Example 2](https://www.dbai.tuwien.ac.at/proj/sudema/papers/aij-guarantees.pdf#page=15) give an earlier Pareto failure for sequential Phragmén in which some voters are indifferent. Our comparisons require a strict increase for every voter.

## 1. The clock and the upper bound

Voters of positive masses $\mu_i$ accrue balances at rates $\mu_i$ from time zero. Buy an unelected candidate as soon as its supporters' total balance reaches one and reset those supporters' balances to zero. Ties are processed one purchase at a time, rechecking balances after each purchase. Append unsupported names after all supported ones. This is the usual load formula of sequential Phragmén, since the next prospective purchase time is one plus the sum of mass-weighted last reset times over the supporters, divided by their total mass. Rational masses become equal by scaling to integers and cloning. Scaling all masses by a common factor merely divides all times by that factor.

Set $g=d/3$. Suppose that $G(W,x)\ge g$. Then $W$ is nonempty and does not include every supported candidate. Its last purchase has positive time $T$. For a winner $c$ write $d_c=1-x_c$. The total deficit
$$
 D=\sum_{c\in W}d_c=\sum_{c\notin W}x_c
$$
is positive. For a voter $i$ let $r=|W\cap A_i|$, $h=\sum_{c\in W\cap A_i}d_c$ and $b=\sum_{c\in A_i\setminus W}x_c$. The gain condition and ballot length give
$$
 g+h\le b\le 3g-r,\qquad r\le 2g-h.
 \tag{1}
$$

In particular $0\le h\le r$, so (1) gives $h\le g$.

Scale time by $T$. Write $\Delta_1,\ldots,\Delta_r$ for the consecutive intervals ending at this voter's resets, and $\Delta_{r+1}$ for the final interval up to normalized time one. They sum to one and may include zeros. Write $d_j$ for the deficit of the corresponding winner and set $d_{r+1}=0$. Thus $\sum_j d_j=h$ and $\sum_j d_j^2\le h$. Let $H_i=\sum_j d_j\Delta_j$.

Sample the normalized time uniformly on $[a,1]$ where $a=1/(2g+1)$. Denote the voter's average balance divided by $\mu_i T$ by $L_i$. Over $[0,1]$ the integral of the time since the last reset is $\frac12\sum_j\Delta_j^2$. On $[0,a]$ it is at most $a^2/2$. Hence
$$
 L_i\ge\frac{\sum_j\Delta_j^2-a^2}{2(1-a)}.
$$
For $y=(1-a)/(g+h)$, completing the square and applying Cauchy–Schwarz gives
$$
 \sum_j\Delta_j^2-2yH_i
 \ge \frac{(1-yh)^2}{r+1}-y^2 h
 \ge \frac{(1-yh)^2}{2g-h+1}-y^2 h
 \ge a^2.
$$
Indeed the difference between the last expression before $a^2$ and $a^2$, multiplied by $(2g-h+1)(2g+1)^2(g+h)^2$, equals
$$
 (g-h)^2\big(2g(2g+1)+h\big).
$$
Together with (1) this proves $bL_i\ge H_i$.

Each unelected candidate has supporter balance strictly less than one except possibly at finitely many purchase times. Multiply its strict mean bound by $x_c$ and sum, writing $b_i$ for the value of $b$ at voter $i$. The payments for each winner sum to one. Therefore
$$
 D>T\sum_i\mu_i b_i L_i\ \ge\ T\sum_i\mu_i H_i=D,
$$
a contradiction. This also proves the claimed integral upper bound.

## 2. Planning the purchase times

Fix an integer $s\ge1$. We construct a profile with $3s+1$ approvals per voter. Each voter approves one name in each of $s+1$ successive layers and exactly $2s$ outside names. We will keep the first layer and replace all other layers by the outside names. Thus the difference in approval counts will be $2s-s=s$ for every voter.

We first design times for a continuum of phases $u\in[0,1]$ and then verify finite schedules with strict slack. No election with a continuum of voters is required. The main idea is to stagger each layer over one time unit. At steady spacing the total unspent balance per unit mass is about $1/2$. We perturb the first layer and propagate the perturbation to increase the number of seats available for outsiders while keeping this balance small.

Choose a nonnegative Lipschitz function $f_1$ supported in $[3/4,7/8]$ with integral one, for example the tent of height $16$ with peak at $13/16$. For $j=2,\ldots,s+1$ set
$$
 f_j(u)=e^u\left(\int_0^1 f_{j-1}(v)\,dv-\int_0^u e^{-v}f_{j-1}(v)\,dv\right).
$$
Write $\bar f_j=\int_0^1 f_j$. Differentiating and using $f_j(0)=\bar f_{j-1}$ gives
$$
 f_j(u)=\bar f_{j-1}+\int_0^u (f_j(v)-f_{j-1}(v))\,dv .
 \tag{2}
$$
In particular $f_j(1)=\bar f_j$. All these functions are bounded and Lipschitz for fixed $s$.

Crucially $\bar f_{s+1}>1$. For $0<u\le3/4$, $f_2(u)=e^u>1$. For $u\ge3/4$,
$$
 f_2(u)\ge e^u(1-e^{-3/4})\ge e^{3/4}-1>1.
$$
The integral operator defining later functions preserves constants and has nonnegative kernel, strictly positive for $v>0$. Hence all further means exceed one too.

For a small positive parameter $\varepsilon$ set
$$
 T_j(u)=j-1+u+\varepsilon f_j(u).
$$
Each layer has strictly increasing times for small enough $\varepsilon$. The end of the first layer is at time one, before $T_2(0)=1+\varepsilon$. For $j\ge2$ we have $T_j(1)=T_{j+1}(0)$ whenever the next layer exists.

## 3. A finite ensemble of voters

Partition $[0,1]$ into $m$ bins of width $w=1/m$. In each bin take $m^2$ equally spaced midpoints of cells of width $\eta=m^{-3}$. Use $\varepsilon=m^{-3/2}$. We will take $m$ sufficiently large depending only on $s$. In particular
$$
 \eta+w^2=o(\varepsilon),\qquad \varepsilon=o(w).
$$
All estimates below are uniform in the bins and phases for fixed $s$.

A voter type is a finite path $(U_1,\ldots,U_{s+1})$ of these grid points. Use a uniform first phase. At each subsequent step keep the phase with probability $1/2$ and otherwise redraw it uniformly within its bin. Use the resulting probabilities as masses, of total one. Every layer is uniform on the grid, and every path stays in one bin. The transition is symmetric and preserves the uniform distribution. In particular, conditional on $U_j=u$, for $i<j$ the distribution of $U_i$ is
$$
 2^{i-j}\delta_u+(1-2^{i-j})\,\mathrm{Unif}(\text{grid in the bin of }u).
 \tag{3}
$$

An event $(j,u)$ is to reset exactly the voters with $U_j=u$ at time $T_j(u)$. The required expenditure per unit of their mass is
$$
 L_1(u)=T_1(u),\qquad
 L_j(u)=T_j(u)-\mathbb E[T_{j-1}(U_{j-1})\mid U_j=u]\quad(j\ge2).
$$
All are positive. The total expenditure of an event is $\eta L_j(u)$. Let $D$ be the total expenditure on layers $2,\ldots,s+1$. By telescoping and the uniform marginals,
$$
 D=\mathbb E[T_{s+1}(U_{s+1})-T_1(U_1)]
 =s+\varepsilon\big(\bar f_{s+1}-1+O(\eta)\big).
 \tag{4}
$$
The error follows from midpoint sums of Lipschitz functions. In particular $D>s$.

## 4. Outsiders stay below their limit

At any time let $B$ denote the total balance assuming the stipulated resets, still with total mass one. We claim that just before every scheduled event
$$
 B\le \frac12+O(w^2+\eta)<\frac{D}{2s}.
 \tag{5}
$$

In layer one, just before phase $u$, the balance is
$$
 T_1(u)-\eta\sum_{v<u}T_1(v)
 =\frac12-\frac{(1-u)^2}{2}
 +\varepsilon\left(f_1(u)-\int_0^u f_1(v)\,dv\right)+O(\eta).
$$
Up to $7/8$ the negative quadratic term absorbs the bounded perturbation for large $m$. Above $7/8$ the perturbation is negative.

In layer $j\ge2$ the balance just before phase $u$ is
$$
 T_j(u)-\mathbb E[T_{j-1}(U_{j-1})]-\eta\sum_{v<u} L_j(v).
$$
In the sum we may replace $L_j(v)$ by $T_j(v)-T_{j-1}(v)$ at total cost $O(w^2)$. In every complete bin the errors sum to zero by (3). In a partial bin the pointwise errors are $O(w)$ by the Lipschitz bound and the total mass is at most $w$. Thus, up to $O(w^2+\eta)$, the balance equals
$$
 T_j(u)-\int_0^1 T_{j-1}(v)\,dv
       -\int_0^u(T_j(v)-T_{j-1}(v))\,dv=\frac12.
$$
The last equality is exactly (2). This proves (5) by (4) and $\bar f_{s+1}>1$. Between scheduled events the balance is increasing.

## 5. Later layers cannot intervene

We must also check that voters scheduled at $(j,u)$ never have mean balance per unit of their mass as large as $L_j(u)$ at an earlier event. This is why the transitions in (3) mix phases within small bins.

Until the group's own purchase in layer $j$, it does not reset in this layer. Once all its members have reset in layer $j-1$, its mean grows at unit rate to $L_j(u)$, so only earlier times need checking. Layer one itself poses no problem for a layer-one event, since supporters then have no prior resets.

Fix $j\ge2$ and a phase $u$ in a bin with left endpoint $a$ and center $c=a+w/2$. By (3),
$$
 L_j(u)=1+\tfrac12(u-c)+O(\varepsilon).
 \tag{6}
$$
In each preceding layer $i<j$, it suffices to bound the group's mean just before each event of this bin. There are no resets of this group between the bin's end in one layer and its start in the next layer, and the mean increases across such a gap.

Consider first $2\le i<j$ and an event of phase $v$ in the bin. Put $p=2^{i-1-j}\le1/4$. In the absence of the already completed resets in layer $i$, this group's mean balance just before $v$ would be
$$
 T_i(v)-\mathbb E[T_{i-1}(U_{i-1})\mid U_j=u]
 =1+v-c-p(u-c)+O(\varepsilon).
$$
At least $(v-a-\eta/2)/(2w)$ of the group has already reset in this layer by the uniform part of (3). For each such voter the reset removed at least $1-w-O(\varepsilon)>1/2$. The actual mean is therefore at most
$$
 1-\frac w2-p(u-c)+O(\varepsilon+\eta),
$$
since $(v-a)-(v-a-\eta/2)/(4w)\le\eta/2$ for $w\le1/4$ and $v-a\ge\eta/2$. Subtracting this upper bound from (6) gives at least
$$
 \frac w2+\left(\frac12+p\right)(u-c)-O(\varepsilon+\eta)
 \ \ge\ \frac w8-O(\varepsilon+\eta)>0.
$$

If $i=1$ and $a<1/2$, all these bin times are at most $1/2+w+O(\varepsilon)$, strictly less than (6). For $a\ge1/2$ each first-layer reset in the bin removes at least $1/2$. The same count of earlier resets bounds the mean by
$$
 v+O(\varepsilon)-(v-a-\eta/2)/(4w)
 \le a+O(\varepsilon+\eta)\le1-w+O(\varepsilon+\eta).
$$
This too is strictly less than (6). These bounds check every possible intervention.

## 6. Realizing the schedule with unit-cost candidates

Fix $m$ large enough for the strict inequalities just proved. At this point there are only finitely many event times. Perturb them to positive rational values, retaining their order, all strict comparisons in §§4–5, $D>s$ and positivity of the $L_j(u)$. This is possible by continuity, since the distribution of paths is fixed and rational, and $D$ and all pre-event balances are linear in the times. Recompute $L_j(u)$ and $D$ with the perturbed times.

Multiply voter masses by a positive integer $M$ making all $M\eta L_j(u)$ positive integers, and large enough that $MD\ge2s$. At $(j,u)$ introduce $M\eta L_j(u)$ different candidates. Introduce $MD$ outside candidates. Each path splits its mass uniformly and independently over one name in each of its own layer events, and over the $2s$-subsets of the outside names. Voters approve exactly those names. All masses are rational and the electorate can now be made equal by cloning.

Assume all earlier events have occurred as scheduled. At the current event, every candidate of that event sees the same distribution of prior reset times among its supporters. Indeed, conditional on the event phase, the probability of a given label is constant across the paths. Its supporter mass is $M\eta/(M\eta L_j(u))=1/L_j(u)$, so it is exactly affordable. The candidates within this event have disjoint supports. They can therefore be selected in any order at that instant. All other layer candidates are strictly unaffordable by §5 and the increasing mean between resets. Every outside name sees exactly the fraction $2s/(MD)$ of the aggregate balance $MB$, hence strictly less than one by (5). During the purchases at that instant the remaining balances can only decrease. This proves the induction, including every possible tie resolution.

The prefix through the last layer has $MD$ names after its first layer. Replacing precisely those names by the $MD$ outsiders improves every voter by $s$ as claimed. For arbitrary $d$ take $s=\lfloor(d-1)/3\rfloor$. If $s=0$, use the prefix itself as challenger. Otherwise $3s+1\le d$, completing the proof.
