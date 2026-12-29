# Fractional online matching with two choices and known vertex weights

[Bounded-degree matching](README.md) · [Both degree caps](CAPS.md) · [Numerical certificate](chain_check.py)

Each arriving vertex reveals a set of at most two offline neighbors. The offline vertices have unit capacities and known nonnegative weights $w_i$. An arrival can place up to one unit of mass among its neighbors, irrevocably. Mass $z$ placed on $i$ earns $w_i z$. Compare the total earned with the weight of a maximum matching on the entire input. The offline vertex set is finite and known. There is no promise about which vertices ever appear.

**Theorem.** For $H\ge2$ arrivals the best fractional competitive ratio is
$$
 \lambda_H=1-\frac{1}{2B_{H-1}}.
$$
Here $B_j$ is the unique solution of $f_j(B_j)=1/2$ for the scalar iteration below. In particular,
$$
 \lambda_2=3/4,\qquad \lambda_3=\sqrt3-1.
$$
With one arrival greedy is optimal. For arbitrary lengths the best uniform fractional ratio is
$$
 \lambda=1-\frac{1}{2B},\qquad
 0.7317218307029173656721<\lambda<0.7317218307029173656722,
$$
where $f(B)=1/2$ and $f=\lim_j f_j$. A single policy achieves $\lambda$ without knowing the length. Every finite $\lambda_H$ is strictly larger, with
$$
 -\log_2(\lambda_H-\lambda)=H^2+O(H).
$$
All these optima stay the same if each offline vertex is allowed to appear at most $k$ times, for any $k\ge3$. The hard inputs are a path of pairs ending in a singleton, with isolated vertices and empty rows allowed. Even the list of **all** weights can be given in advance.

The finite value $\lambda_H$ also applies to streams of arbitrary length if the maximum matching has size at most $H$. Even this condition can be weakened. It suffices to exclude $H$ successive edges of a simple path, in chronological order with gaps allowed, followed by a later arrival incident to either endpoint of the final edge. The same hard inputs establish sharpness.

The proof has two ingredients. On a path, an adversary can preassign a weight to each successive vertex so that both stopping and continuing pay for the same deduction. This gives the scalar iteration. To handle arbitrary graphs, use its values to divide the cost of an arrival between its two endpoints. Complementary charges make the two contributions add to the price of the arrival. A vertex can appear arbitrarily often, but at most three positive charges enter the estimate for its initial reserve.

## Relation to earlier results

[Aggarwal, Goel, Karande and Mehta](https://arxiv.org/pdf/1007.1271v1) study the vertex-weighted model and give the general $1-1/e$ guarantee. Their §1.2 already treats the case with two vertices on each side. Here the number of vertices is unrestricted and the bound of two is on the number of neighbors of each arriving vertex.

[Bhangale, Chakraborty and Harsha, Theorem 2 and §5](https://drops.dagstuhl.de/storage/00lipics/lipics-vol359-isaac2025/html/LIPIcs.ISAAC.2025.13/LIPIcs.ISAAC.2025.13.html) establish $3/4$ for the unweighted fractional problem. [Buchbinder, Jain and Naor, §5](https://theory.stanford.edu/~tim/f07/bjn.pdf#page=8) allow an item-dependent price shared by its interested buyers. Here the two endpoints of a single arrival can have different prices, fixed by the buyers. [Cohen and Peng, §§5–6](https://drops.dagstuhl.de/storage/00lipics/lipics-vol274-esa2023/LIPIcs.ESA.2023.35/LIPIcs.ESA.2023.35.pdf) distinguish the common item price in §5 from a more general AdWords problem. Their Theorem 11 gives a separation for the latter model, allowing a buyer's bids to change between items. The offline degree assumption in that work and in [Naor and Wajc](https://arxiv.org/pdf/1409.8670v2) is a minimum. Our optional bound of three is a maximum.

## The scalar iteration

On $1\le x\le3$ start with $L_0=0$. For $j\ge1$ set
$$
 f_j(x)=\frac{x-1}{x-L_{j-1}(x)},\qquad
 F_j(x)=\min\{1/2,f_j(x)\},\qquad
 L_j(x)=\max_{1\le s\le x} F_j(s)(x-s).
$$
The maximum can range over $1\le s\le3$ since the line for $s=1$ is zero and a line with $s>x$ contributes at most zero. Thus $L_j$ is nondecreasing and $1/2$-Lipschitz with $0\le L_j(x)\le(x-1)/2$. The maps in the iteration preserve order, so $L_j$ increases weakly to a limit $L$ with the same bounds. Write $R_j(x)=x-L_j(x)$ and $R(x)=x-L(x)$. Every such denominator lies in $[1,x]$ and has secant slopes between $1/2$ and $1$.

The increasing limit $f(x)=(x-1)/R(x)$ is continuous. Interchanging suprema on $s\le x$ gives
$$
 L(x)=\max_{1\le s\le x}\min\{1/2,f(s)\}(x-s).
$$
All the $f_j$ and $f$ are strictly increasing. Indeed for any of the denominators $Q$ and $1\le x<y\le3$,
$$
 (y-1)Q(x)-(x-1)Q(y)\ge(y-x)(Q(x)-(x-1))>0.
$$
The last inequality uses $Q(x)\ge(x+1)/2$ and $x<3$. Since $1-1/x\le f_j(x)\le 2(x-1)/(x+1)$, all roots lie in $[5/3,2]$, as does $B$. The limit root is unique and $B_j\downarrow B$. For the first two roots use $f_1(x)=1-1/x$ and $L_1(x)=(\sqrt x-1)^2$ on $[1,2]$, from the maximizing argument $\sqrt x$. This gives $B_1=2$ and $B_2=1+\sqrt3/2$.

We need concavity of $f_j$ and $f$ on $[1,3]$. A proof using supporting lines is given below. Extend these functions by zero to arguments below one. We use concavity only on the original interval.

## The path upper bound

We prove the finite and uniform results together. In the finite case take $b=B_{H-1}$ and $n=H-2$. In the uniform case take $b=B$ and allow arbitrary $n\ge0$. Put $M=2b$. Measure all mass in units of $1/M$, so each vertex has capacity $M$ and each arrival a budget of $M$. In these units the target is $M-1$ times the weight of a comparison matching. **Surplus** means the scaled value earned minus this target.

For $1\le u\le b$ use $R_m(u)=u-L_m(u)$. For $m<n$ we have
$$
 R_{m+1}(u)=u-\max_{1\le a\le u}(u-a)\frac{a-1}{R_m(a)}.
$$
The clipping does nothing here since $f_{m+1}(b)\le1/2$. At $u>1$ a maximizing $a$ is interior. Thus the ratio
$$
 s=(u-a)/R_m(a)
$$
is strictly between zero and one, as $u\le2$ and $R_m(a)\ge1$.

Suppose one previously introduced vertex is still available to the comparison matching. Normalize its weight to one, let $v$ be its actual free capacity, and fix a reference capacity $u$. At depth $m$ there is a continuation of $m+1$ rows with surplus at most
$$
 R_m(u)-(M-1)+(v-u)_+.
 \tag{1}
$$
In this calculation the suffix comparison matches that vertex and each newly introduced vertex. All additional weights can be specified before using the policy's actions. Normalization only divides the estimate by the current weight.

At depth zero present the singleton. This also suffices at $u=1$, padding with empty rows. For depth $m+1$ present the pair of the old vertex and a new one of weight $s$, determined by $u$ and the optimizing $a$ above. Let $z,c$ be allocations to the old and new vertices, with $z\le v$ and $z+c\le M$.

* If $z\ge a$, match the new vertex on this row and present the old singleton. Its remaining capacity is $v-z$. The surplus is at most
$$
 v-(M-1)+s(1-z)\le R_{m+1}(u)-(M-1)+(v-u)_+ .
$$
* If $z<a$, match the old vertex on this row and continue at depth $m$ with the new one at reference $a$. By (1) the surplus is at most
$$
 \begin{aligned}
 z-(M-1)+s[c+R_m(a)-(M-1)+(M-c-a)_+]
 &\le z-(M-1)+s[1-z+R_m(a)]\\
 &\le a-(M-1)+s[1-a+R_m(a)]\\
 &= R_{m+1}(u)-(M-1).
 \end{aligned}
$$
The first inequality uses $\max(c,M-a)\le M-z$. The second uses $s\le1$, and the equality uses $sR_m(a)=u-a$.

Only one branch continues, so precompute successive references and weight ratios along it and assign the products to distinct labels. Stopping leaves unused labels isolated and uses empty rows for padding. There is no change of weights after a policy has acted.

Open with two unit weights. Carry the more loaded vertex, of remaining capacity $v$, and match the other one offline. The opening earns at most $\min(M,2(M-v))$, which plus $(v-b)_+$ is at most $M$. Apply (1) with reference $b$ at depth $n$. The total surplus is at most
$$
 M-2(M-1)+R_n(b)=2-b-L_n(b).
$$
For the finite root this is zero. For the limiting root it tends to zero since $L(b)=2-b$. The comparison matching includes at least one unit weight. Every carried vertex occurs in at most its introducing pair, the next pair and the terminal singleton. Thus the upper bound works with at most three appearances, without assuming full spending.

This also gives an upper bound against randomized policies on fixed inputs. Average the policy's allocations over its private random tape on each exogenous prefix, retaining the actual internal histories in that average. The resulting prefix allocations are feasible by linearity and have the same expected value on every fixed stream. Selecting a branch using these averages fixes an input without access to any realized coin. The upper bound includes randomized integral policies. The lower bound below is fractional.

## Complementary charges

Let $j$ count the arrivals still to come, including the one about to be processed. For the uniform policy put $j=\infty$ at every step and use $f_\infty=f$, $L_\infty=L$ and $\infty-1=\infty$. Otherwise $j$ starts at $H$. For $j\ge2$ define
$$
 C_j(x)=
 \begin{cases}
 f_{j-1}(x)&0\le x<b,\\
 1/2&x=b,\\
 1-f_{j-1}(M-x)&b<x\le M.
 \end{cases}
$$
These functions are nondecreasing, take values in $[0,1]$ and satisfy $C_j(x)+C_j(M-x)=1$. They vanish for $x\le1$. We allow jumps at $b$.

The reserve for a vertex with remaining capacity $u$ is determined by
$$
 P_1(u)=u,\qquad
 P_j(u)=\inf_{0\le x\le u}\{x+(1-C_j(x))P_{j-1}(u-x)\},
 \qquad 0\le u\le M. \tag{2}
$$
For $P_\infty$ apply the operation on the right **three times**, each time using $C_\infty$, starting with the identity. We will check that a fourth application has no effect, so (2) holds for $\infty$ too.

Each iteration yields a nonnegative function vanishing at zero. Choosing $x=0$ shows $P_j(u)\le P_{j-1}(u)\le u$. Every iterate is nondecreasing and 1-Lipschitz. Indeed, when $u$ increases to $v$, a fixed choice $x\le u$ changes its cost by an amount in $[0,v-u]$ by induction. Choices $u<x\le v$ cost at least $u$, which already bounds $P_j(u)$ from above. Take infima. This argument does not require a minimizing choice.

### Initial reserve

Expanding (2) from any initial capacity $u$ gives an infimum over nonnegative amounts $x_1,\ldots,x_m$ with sum at most $u$. The loss subtracted from $u$ is
$$
 \sum_{i=1}^m c_i\left(u-\sum_{l\le i}x_l\right)
                  \prod_{l<i}(1-c_l), \tag{3}
$$
where $c_i=C_{H+1-i}(x_i)$ for $m=H-1$, or $c_i=C_\infty(x_i)$ for the stationary iteration. This expansion follows by distributing the nonnegative multipliers through the successive infima. Replacing any $x_i\le1$ by zero preserves its charge and can only increase (3). At most three positive amounts remain since $u\le M\le4$. With identical charges we can delete zero slots or insert them freely. This proves the asserted stabilization after three iterations. With time-dependent charges we keep the original indices.

We claim that
$$
 P_H(M)=M-1,\qquad P_\infty(M)=M-1
$$
with $M$ taken for the corresponding case. At $u=M$, choosing $x_1=M-1$ and all other amounts zero gives loss one. For the reverse bound consider the positive amounts that remain in (3). Write $t=b-1$. In either case $t\le1$. Whenever two or more slots are present we also have $t^2\le3/4$ since $b\le B_2$.

**One positive amount.** For all relevant $j$ and $x$ we have
$$
 C_j(x)(M-x)\le1. \tag{4}
$$
If $x>b$, put $y=M-x$. For $y\ge1$ use $f_{j-1}(y)\ge1-1/y$, and for $y<1$ use $C_j(x)\le1$. If $x=b$, use $b\le2$. If $1<x<b$, put $r=x-1$. Since $L_{j-2}(x)\le2-b$ by the root equation and monotonicity in both arguments,
$$
 C_j(x)\le r/(t+r). \tag{5}
$$
Now $r(2t-r)\le t^2\le t$ implies (4). The charge is zero for $x\le1$.

**Two positive amounts.** Let $x>1$ be the first amount, with index $j$, and $a>1$ the second with index $i\le j-1$. In the stationary case use $i=j=\infty$. Write $y=M-x\ge a$. We need
$$
 (1-C_j(x))[y-C_i(a)(y-a)]\ge y-1.
$$
If $a<b$, then $C_i(a)\le F_{j-2}(a)$, using $F_\infty=\min(1/2,f)$. Hence the bracket is at least $y-L_{j-2}(y)$. Also $1-C_j(x)\ge f_{j-1}(y)$. This follows by reflection for $x>b$, the root bound at $x=b$, and for $x<b$ by concavity at the midpoint $b$ of $x,y\in[1,3]$, where $f_{j-1}(b)\le1/2$. Multiplication proves the claim.

If $a\ge b$, then $x\le b$. By (4),
$$
 C_i(a)(y-a)\le\frac{y-a}{M-a}\le1-\frac{x}{b}.
$$
For $x=b$ we have $y=a=b$ and (4) suffices. Otherwise use (5) and the fact that the first remainder $y$ dominates the second loss. Thus (3) is at most
$$
 \frac{r(M-x)+t(1-x/b)}{t+r}\le1.
$$
The last inequality is $r^2-(2t-t/b)r+t/b\ge0$. The discriminant is nonpositive since $t(1+2t)^2\le4(1+t)$, by $4t^2\le3$ and $4t^3\le3t$.

**Three positive amounts.** Each is less than $M-2\le b$. Write them as $1+\alpha,1+\beta,1+\gamma$ with $s=\alpha+\beta+\gamma\le2t-1\le1$. Expression (3) increases weakly in each charge. Conditional on surviving to any slot, the remaining loss is a convex combination of its remainder and the loss from the next slot, so the former bounds the latter by backwards induction. Using (5), increase the charges to $\alpha/(t+\alpha),\beta/t,\gamma/t$, all in $[0,1]$ since $s\le t$. Drop the second survival factor from the last term. The result is at most
$$
 \begin{aligned}
 &\frac{\alpha(1+2t-\alpha)+\beta(2t-\alpha-\beta)+\gamma(2t-1-s)}
        {t+\alpha}\\
 &\quad=\frac{\alpha+2ts-(s^2+\alpha^2+\beta^2+\gamma^2)/2-\gamma}
                  {t+\alpha}
 \le1.
 \end{aligned}
$$
Indeed $\alpha^2+\beta^2+\gamma^2+2\gamma\ge s^2/2$ by $\alpha^2+\beta^2\ge(s-\gamma)^2/2$ and $s\le1$. The function $2ts-3s^2/4$ increases on $[0,2t-1]$ and has right endpoint value $t^2+t-3/4\le t$. This completes the proof of the initial reserve.

## The online policy

Start each label $i$ with capacity $u_i=M$. With $j\ge2$ arrivals remaining, including $j=\infty$, use the following rule.

* If total free capacity on the row is at most $M$, fill it all. Set the price $p=0$.
* Otherwise the row contains two labels, with free capacities $u,v$. Put $\delta=u+v-M\in(0,\min(u,v)]$. Leave them with capacities $s,\delta-s$, respectively, choosing $s\in[0,\delta]$ so that
$$
 w_1 P_{j-1}(s)=w_2 P_{j-1}(\delta-s)=p.
$$
Such $s$ exists by continuity and the opposite weak signs of the difference at the endpoints. One may take the least root. The two allocations are nonnegative and sum to $M$.

When $j=1$ choose any incident label maximizing $w_i u_i$ and fill its remaining capacity. Skip empty rows. All choices can be made with a fixed tie order. Neither the comparison matching nor the proof's sets of unused labels are inputs to the rule.

For every prefix with $j\ge1$ rows remaining, every matching of the prefix using labels $W$, and every set $S$ of labels disjoint from $W$, the scaled earnings $A$ satisfy
$$
 (M-1)\left(\sum_{i\in W} w_i+\sum_{i\in S}w_i\right)
 \le A+\sum_{i\in S}w_i P_j(u_i). \tag{6}
$$
The initial condition holds by the initial reserve. Consider a step with $j\ge2$, with amounts $z_i$ taken, zero off the row. For **any** set $D$ of labels,
$$
 p\le\sum_i w_i z_i+
 \sum_{i\in D} w_i[P_{j-1}(u_i-z_i)-P_j(u_i)]. \tag{7}
$$
For an incident label in $D$, (2) bounds its contribution below by $p C_j(z_i)$ since $p=w_i P_{j-1}(u_i-z_i)$. For an incident label outside $D$, use
$$
 p\le w_i(M-z_i), \qquad C_j(z_i)(M-z_i)\le z_i
$$
by (4) for $z_i\ge1$ and the zero charge otherwise. Off the row, contributions are nonnegative by $P_j\le P_{j-1}$. If $p>0$ the two amounts sum to $M$ and the charges sum to one. This proves (7) including zero prices and zero weights.

Given the extended matching and unused set $S$, take $D=S$ if the matching skips this row, or $D=S\cup\{i\}$ if it takes label $i$. In either case $D$ was unused by the previous matching. Add (7) to (6) for that matching and $D$ and cancel the old reserves. In the second case the new reserve of $i$ is exactly $p$, cancelling the left side of (7). In the first case we can drop the extra nonnegative $p$. This proves (6) after the step.

For the stationary policy take $S=\emptyset$ at any prefix. For a known horizon, apply (6) just before the last arrival, with $S=\emptyset$ if the matching skips and $S=\{i\}$ if it takes $i$. The final greedy gain covers $w_iP_1(u_i)=w_i u_i$ in the second case. Dividing by $M$ finishes both lower bounds.

For a stream of length at most $H$, trailing empty rows give the same result even when the stopping time is unknown. The weighted matching benchmark is also unchanged if the offline solution may split mass, by integrality of the bipartite matching polytope. On any fixed input, the expected prefix loads of a randomized policy are feasible fractional loads, so randomizing fractional allocations cannot improve the ratio. The construction is a real-valued policy. Its definition by extrema makes no computational complexity claim.

## Concavity without differentiating a maximum

All the iterates $f_j$ are concave on $[1,3]$. We will also use
$$
 s(F_j(t)-F_j(s))\le t-s\quad (1\le s\le t\le3).
$$
For $j\ge1$ put $Q(x)=x-L_{j-1}(x)$. Since $Q(t)-Q(s)\ge (t-s)/2$, we have
$$
 Q(t)(f_j(t)-f_j(s))\le (t-s)(1-f_j(s)/2).
$$
Also $s/Q(t)\le s/Q(s)\le 1+f_j(s)/2$, proving the bound before clipping. Clipping preserves both this bound and concavity.

The base function $f_1=1-1/x$ is concave. For the induction let $H=F_j$ be concave with $j\ge1$, and fix $1<x\le3$. Any maximizer $t$ of $(x-t)H(t)$ has $1<t<x$ since an interior midpoint gives positive value. Write $h=H(t)$ and $m=h/(x-t)$. Then
$$
 H(s)\le h+m(s-t)\quad (1\le s\le3).
$$
Indeed, at $t+\theta(s-t)$ substitute the chord value $h+\theta(H(s)-h)$, with $0<\theta<1$. The product of this chord with $x-t-\theta(s-t)$ is at most $h(x-t)$ by optimality if the second factor is nonnegative, and by signs otherwise. Cancel, divide by $\theta$ and let $\theta$ decrease to zero. Taking $s<t$ and using the secant bound gives $sm\le1$, hence $tm\le1$.

Let $P=x-L_j(x)$ and $E=1+(t-1)h=P-(x-1)(1-h)$. Since $h\le t-1$ and $h\le1/2$,
$$
 (1-h)(2+(2t-3)h)\ge (1-h)(2-h+2h^2)
 =1+(1-2h)(1-h+h^2)\ge1 .
$$
Consequently $mP=tm+(1-h)h\le2(1-h)E$.

For $1\le y\le3$ set $d=y-x$. Completing the square in $s-t$ gives, for $s\le y$,
$$
 H(s)(y-s)\le \bigl(h+m(s-t)\bigr)(y-s)
 =L_j(x)+hd+md^2/4-m(s-t-d/2)^2.
$$
Therefore $y-L_j(y)\ge P+(1-h)d-md^2/4$. The affine function
$$
 A(y)=\frac{(x-1)P+Ed}{P^2}
$$
is nonnegative, since its numerator at $y=1$ is $(x-1)^2(1-h)$. Its numerator at $3$ is $2P-(1-h)(x-1)(3-x)\le2P$. Multiplying the denominator bound by $A$ yields
$$
 A(y)(y-L_j(y))-(y-1)
 \ge \frac{d^2}{P^2}\left((1-h)E-\frac m4((x-1)P+Ed)\right)\ge0.
$$
Thus $A$ majorizes $f_{j+1}$ everywhere and agrees with it at $x$. At $x=1$ use $A(y)=y-1$. These supporting lines give concavity, which passes to the pointwise limit.

## Local path conditions and unbounded streams

Let $D\ge1$ be an integer and $H=D+1$. A chronological path consists of distinct offline labels $v_0,\ldots,v_r$ for which the pairs $\{v_{j-1},v_j\}$ occur in this order, at strictly increasing times. Gaps are allowed. There are $r$ edges. Empty rows and singleton rows cannot be path edges.

**Theorem.** The exact ratio remains $\lambda_H$ under any nonempty selection of the following conditions.

* A chronological path has at most $D$ edges.
* No chronological path of $H$ edges is followed, at any later time, by a row touching either label of the last pair.
* A maximum cardinality matching has at most $H$ edges.
* There are at most $H$ known offline labels.
* There are at most $H$ arrivals, or the number of arrivals is fixed at $H$ and announced.

One may also impose at most $k$ appearances per offline label for any $k\ge3$, counting singletons. The policy needs only $D$ beyond the usual input information. The second condition alone permits arbitrarily many arrivals and arbitrarily large matchings. For example, every star satisfies it at $D=2$, regardless of the order of its pairs or the multiplicity of its leaves' appearances. The same holds for disjoint unions of stars with any interleaving.

The second condition follows from any other one. For the matching-size implication, suppose a later row touches label $q$ of the last pair of an $H$-edge path. Root the path at $q$. Match each path row to its endpoint farther from $q$, then match the later row to $q$. This matches $H+1$ distinct labels, including when the later row repeats the pair. Conversely, the earlier upper construction satisfies **all** conditions simultaneously. There are $H$ predeclared labels, $H$ rows after padding, at most $D$ pairs and at most three appearances of any label. It is enough to give the lower bound under the second condition.

### A separate index at each label

Use $b=B_D$ and $M=2b$. Each offline label has an index in $\{0,\ldots,D\}$, initially $D$.

* Fill every row whose total remaining capacity is at most $M$. Keep the indices unchanged.
* Otherwise the row is a pair. If its two indices $i,e$ are positive, call the row **regular**. It will spend exactly $M$. Set its two indices to $i'=\min(i,e-1)$ and $e'=\min(e,i-1)$, using both old values.
* On any other overfull pair, fill the one label with larger weight times remaining capacity, breaking ties arbitrarily. Retire both labels. This row may spend less than $M$.

Indices of other labels are unchanged. To justify retirement, the algorithm has the following witness at each live label with index $i$. A chronological path of $D-i$ regular pairs ends there, and the total free capacity on its labels is at most $M$. A single vertex works initially. A witness is preserved whenever the index is unchanged, since free capacities only decrease. At an overfull pair the other endpoint cannot already belong to the witness, since that would give free capacity exceeding $M$ within it. Whenever the index decreases, extend the other endpoint's witness by this regular pair. The added label contributes at most $M$ free capacity before the step, and the step spends $M$ in the union. This proves the invariant. On a retiring pair a zero index therefore certifies a chronological path of $D+1$ edges after extension by this pair. By the second condition neither endpoint can occur again. No full-spending assertion was needed for this final extension.

### Transposed charges

For a regular pair with old indices $i,e$, charge the first endpoint
$$
 C_{i,e}(x)=
 \begin{cases}
 f_i(x)&x<b,\\
 1/2&x=b,\\
 1-f_e(M-x)&x>b.
 \end{cases}
$$
The second uses the transposed indices. In particular $C_{i,e}(x)+C_{e,i}(M-x)=1$. The charge on a large allocation uses the opposite endpoint's index.

For initial index $m$ and free capacity $u\in[0,M]$, let $T_m(u)$ be the infimum over all finite sequences of the following slots. Stopping costs $u$. To take a slot, choose $1\le i\le m$ and $1\le e\le D$, spend $x\in[0,u]$, and continue at index $\min(i,e-1)$ with capacity $u-x$. If the continuation costs $Q$, this slot costs $x+(1-C_{i,e}(x))Q$. In particular
$$
 T_i(u)\le x+(1-C_{i,e}(x))T_{\min(i,e-1)}(u-x).
$$
For each fixed sequence of indices, taking infima over amounts gives a nonnegative nondecreasing 1-Lipschitz function bounded by $u$, just as for (2). The infimum over sequences inherits these properties. In the loss formula (3), deleting a slot of amount at most one can only increase the loss, since its charge is zero. Deletion is legal because the indices never increase and a slot may choose a smaller index. At most three positive charges remain.

We have $T_D(M)=M-1$. A single amount $M-1$ gives loss one. Inequalities (4) and (5) hold for each mixed charge by their original proofs, using $L_{i-1}(x)\le L_{D-1}(b)=2-b$ for the small side. The three-amount proof uses only (5), the charge range and $(b-1)^2\le3/4$. Multiple slots require $D\ge2$, so this last bound holds.

For two amounts $x,a>1$ let the respective indices be $(i,e),(\ell,h)$, so $\ell<e$. Write $y=M-x\ge a$. If $a\ge b$, use the large-second case already proved, which needs only (4) and (5). Otherwise take $p=e$ if $x>b$, and $p=D$ if $x\le b$. Then $p\ge2$ and $\ell\le p-1$, so
$$
 C_{\ell,h}(a)(y-a)\le L_{p-1}(y),\qquad
 1-C_{i,e}(x)\ge f_p(y).
$$
For the second inequality we have equality when $x>b$ by definition and when $x=b$ by the root equation. For $x<b$ use $f_i(x)\le f_D(x)$ and $f_D(x)+f_D(y)\le 2f_D(b)=1$. Here $x,y\in[1,3]$. Multiplication yields
$$
 (1-C_{i,e}(x))(y-C_{\ell,h}(a)(y-a))\ge y-1,
$$
as required.

### Paying for a comparison edge

On a regular pair with capacities $u,v$, put $\delta=u+v-M$ and leave capacities $s,\delta-s$ so that
$$
 w_1 T_{i'}(s)=w_2 T_{e'}(\delta-s)=p.
$$
Existence follows from the same continuity argument. Set $p=0$ on a row that fits.

Use (6) with individual reserves $T_m$ at the current indices. Restrict $S$ to live labels unused by the comparison matching. That matching itself may use retired labels. On a regular row (7) follows from the slot inequality and the two transposed charges. The same inequality holds at price zero on a row that fits, by the Lipschitz bound and the zero final reserves of its incident labels. Off the row the reserves are unchanged. Thus the earlier insertion of the newly matched label into the preceding test set applies.

On a retiring row the new $S$ omits both incident labels. Its reserves are unchanged, so a skipped comparison row is harmless. If the matching takes one endpoint, add it to the preceding test set. Its prior reserve is at most its weight times its free capacity. The greedy gain covers this for either possible choice. This proves (6) for all prefixes and finishes the proof by taking $S=\emptyset$.

## How much knowing the horizon helps

Put $D=B-1$ and $e_n(d)=L(1+d)-L_n(1+d)$ on $0<d\le D$. Write $N=n+1$ and $H=n+2$. We have the following two-sided bounds.
$$
 \frac{(d/(1+d))^{2N}}{2^{N(N+1)}}\ \le\ e_n(d)
 \ \le\ \frac{d^{2N}}{2^{N(N+1)}},
 \qquad
 \frac{e_n(D)}{12}\ \le\ \lambda_H-\lambda
 \ \le\ \frac{9e_n(D)}{50}.
$$
In particular $-\log_2(\lambda_H-\lambda)=H^2+O(H)$. We can also identify the linear term in this exponent.

### Explicit bounds

Every relevant maximization has objective $s(d-s)/R(1+s)$, $0\le s\le d$, where $R(x)=x-L(x)$ or $x-L_j(x)$. There is no clipping for these inputs. All maximizing $s$ obey
$$
 d/(2+d)\le s\le d/2.
$$
The maximum is positive and interior. The upper bound follows by comparing with $d-s$ since $R$ is strictly increasing. If $d-2s>sd$, choose $y>s$ so close to $s$ that $d-s-y>sd$. The numerator gains $(y-s)(d-s-y)>sd(y-s)$, whereas the denominator gains at most $y-s$ and starts at least one. Thus the quotient strictly increases, a contradiction.

At $n=0$ use the midpoint test for the lower bound and $s(d-s)\le d^2/4$ for the upper. At step $n+1$ evaluate the two objectives at the same $s$. Their difference is
$$
 \frac{s(d-s)e_n(s)}{(1+s-L(1+s))(1+s-L_n(1+s))}.
$$
At an optimizer for the limit this bounds $e_{n+1}(d)$ above. The multiplier is at most $d^2/4$ and $s\le d/2$. At an optimizer for the finite stage it bounds $e_{n+1}(d)$ below. The multiplier is at least $(s/(1+s))^2$, since $s\le d-s$, and $s/(1+s)\ge d/(2(1+d))$. Substitution gives the induction.

The two roots $B$ and $B_{H-1}$ satisfy $x+L(x)=2$ and $x+L_n(x)=2$, respectively. At $B$ the latter left side has deficit $e_n(D)$, and its secant slopes lie in $[1,3/2]$. Therefore
$$
 2e_n(D)/3\le B_{H-1}-B\le e_n(D).
$$
Divide by $2B B_{H-1}$ and use $5/3\le B\le B_{H-1}\le2$.

### Second-order constant

Let $s(d)$ denote the limiting maximizer. Write $d_0=d$, $d_{k+1}=s(d_k)$, and
$$
 \rho(d)=\lim_{k\to\infty}2^k d_k.
$$
The optimizer bounds imply that $2^kd_k$ decreases and $2^kd_k/(1+d_k)$ increases from $d/(1+d)>0$. The two have the same limit since $d_k\to0$.

Then
$$
 \lim_{H\to\infty}
 \left(2^{(H-1)H}(\lambda_H-\lambda)\right)^{1/(2(H-1))}=\rho(D).
$$
To see this, each maximizer is unique. The objective equals $f(1+s)(d-s)$ or $f_j(1+s)(d-s)$ with $j\ge1$. The product is strictly concave since the first factor is strictly increasing and concave and the second is decreasing affine and nonnegative. The finite objectives converge uniformly by the first bound and denominators at least one. If $d'\to d>0$ and the finite index tends to infinity, the corresponding optimizer converges to $s(d)$ by compactness, uniqueness and continuity (rescale $s=d'v$, $v\in[0,1]$).

For fixed $k$, iterate the upper difference inequality $k$ times along the limiting optimizers, and the lower one $k$ times along the finite optimizers with index decreasing by one at each step. As $n\to\infty$ the first $k$ finite choices converge to their limiting counterparts, and all $k$ multipliers on each side converge to strictly positive finite numbers. Apply the initial two-sided bounds to the remaining $e_{n-k}$ at the resulting arguments. Since
$$
 N(N+1)-(N-k)(N-k+1)=2kN-k(k-1),
$$
the liminf and limsup of $(2^{N(N+1)}e_n(d))^{1/(2N)}$ are bracketed by $2^k d_k/(1+d_k)$ and $2^k d_k$. Let $k$ grow and use the root comparison.

## Verifying the decimal interval

Write $F=\min(f,1/2)$, $L(z)=\max_{1\le t\le z} F(t)(z-t)$,
$R(z)=z-L(z)$ and $f(z)=(z-1)/R(z)$. Work throughout on $[1,2]$.
Since $1\le R(z)\le z$, we start at $x=1+d$ with
$$
 \ell=d/(1+d)\le f(x),\quad f(t)\le A(t)=h+m(t-x),
 \qquad h=d,\quad m=1.
$$
The seed $d$ and number of updates are just witness data. At each contact
we check $0<\ell\le h\le1/2$ and $m>0$. In particular $F(x)\ge\ell$.
For $z\ge x$, evaluating at $x$ gives $L(z)\ge\ell(z-x)$.
For **every** $z$ in the domain, completing the square as in the concavity argument gives
$$
 L(z)\le\max_{t\in\mathbb R} A(t)(z-t)=\frac{A(z)^2}{4m}.
$$
The replacement of $F$ by $A$ is made only on $1\le t\le z$ before
extending the quadratic's domain.

Choose $y=x+h/m$, so the quadratic for $z=y$ peaks exactly at $x$.
Set $p=y-h(y-x)$, $r=1-h$, $e=p-(y-1)r$, $u=z-y$. Then
$$
 R(z)\ge p+ru-mu^2/4,\qquad
 f(y)\ge\frac{y-1}{y-\ell(y-x)}.
$$
The last fraction becomes the new $\ell$. To propagate the upper bound
form $N=(y-1)p+eu$ and $A_+(z)=N/p^2$. We check $p,e>0$.
At $z=1$ the numerator is $(y-1)^2r\ge0$, so $A_+\ge0$. Consequently
$$
 A_+(z)R(z)-(z-1)\ge
 A_+(z)(p+ru-mu^2/4)-(z-1)
 =\frac{u^2}{p^2}\left(re-\frac{mN}{4}\right).
$$
Since $N$ increases with $z$, checking $4re\ge mN(2)$ suffices.
Thus $A_+$ majorizes $f$ everywhere, with new $(x,h,m)=(y,(y-1)/p,e/p^2)$.
No contact has to be an exact optimizer for the unknown $f$.

For the proposed endpoints map $v\mapsto 1/[2(1-v)]$ to obtain $a<b$.
All contacts lie in $(1,a)$. The final checks prove
$$
 a+L(a)\le a+A(a)^2/(4m)<2<b+\ell(b-x)\le b+L(b).
$$
Since $L$ is nondecreasing, $z+L(z)$ increases strictly. It equals 2 at
$B$ because $f(B)=1/2$. Hence $a<B<b$, giving the displayed bracket.

## Formal statements

The Lean statements compare deterministic real-valued fractional allocations with every integral matching of the revealed input. All weights are fixed before the first row. The upper bounds even allow a different policy at each announced horizon. The lower bounds give prefix policies. Each module uses the namespace `DegreeGap.Pair`.

* [PairCurves.lean](../../lean/PairCurves.lean) defines the scalar iteration and proves the decimal enclosure in `Root.interval`.
* [PairStationary.lean](../../lean/PairStationary.lean) proves the complementary charge estimates, constructs a stationary policy and proves `Root.lower`.
* [PairChains.lean](../../lean/PairChains.lean) gives `Window.fixed_weights`, `exact_weighted_pairs`, `FiniteRoot.gap` and `FiniteRoot.strict`. They cover the fixed weight list, exact uniform ratio, finite error bounds and strict improvement.
* [PairCapacity.lean](../../lean/PairCapacity.lean) gives `exact_by_horizon`, `exact_by_rank`, `exact_by_path` and `FiniteRoot.intermediate`. For $H=n+2$ the finite proof uses the more general local policy with $D=n+1$. The intermediate theorem accepts any promise between the hard instances and the path condition.

The one-row observation, closed expressions for the first two roots, reduction by averaging randomized policies, fractional offline comparison and second-order limit are written arguments. The real-valued existence proof gives no bit complexity bound.
