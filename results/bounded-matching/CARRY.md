# A first-order gap by regrouping survivors

In the [unweighted model](PROOF.md), $d\ge2$ bounds the number of neighbors of each arrival, $a=1-1/d$, $F(d)=1-a^d$ is the fractional optimum and $I(d)$ is the randomized integral optimum. We prove
$$
 \boxed{\displaystyle
 \frac1{4e^2}\le\liminf_{d\to\infty}d(F(d)-I(d))
 \le\limsup_{d\to\infty}d(F(d)-I(d))\le\frac1{2e}.}
$$
Thus the gap has order $1/d$. The rightmost inequality is classical. The Ranking algorithm of [Karp, Vazirani and Vazirani](https://ics.uci.edu/~vazirani/KVV.pdf) achieves $1-1/e$ on arbitrary graphs, as shown for example by [Devanur, Jain and Kleinberg](https://epubs.siam.org/doi/10.1137/1.9781611973105.7). Therefore $F(d)-I(d)\le 1/e-a^d=1/(2ed)+O(d^{-2})$.

For the leftmost inequality we give finite input distributions with perfect matchings and offline degrees at most $2d+1$. Every greedy integral policy has the same expected ratio
$$
 Q_d=F(d)-\frac1{4e^2d}+O(d^{-3/2})
$$
on these inputs. This coefficient describes the construction. The [finite estimate](FINITE.md) gives $F(d)-I(d)>1/(120d)$ at this same depth and switch. We leave open the optimal coefficient. Using a separate schedule of possibly greater depth, we also show that the [fully mixed upper bound](LIMIT.md) is strictly larger than $I(d)$ at **every** $d\ge3$.

## Two ways of grouping the survivors

Use the independent hidden permutations of the [shuffled grid](SHUFFLE.md), starting with $d^L$ labelled offline vertices. Each layer has one arrival per group of $d$. After the decision, uniformly permute the labels within each group and retire the last slot. End with one singleton per surviving slot. The new feature is that we can choose in advance whether a group will inherit most of its labels from one previous group or take one from each of $d$ groups.

At layer $j$, index the groups by a word in $[d-1]^{j-1}$ and a word in $[d]^{L-j}$. First use any fixed bijection of offline labels to the initial slots. To form layer $j+1$, fix the first word and the suffix of the second word after its first letter. This gives a block of $d$ groups indexed by that letter. Create $d-1$ groups by appending $i\in[d-1]$ to the first word and deleting the first letter of the second. Use one of two rules throughout the layer.

* **Mix.** New group $i$ gets surviving slot $i$ from each old group.
* **Keep.** New group $i$ gets all $d-1$ survivors of old group $i$, plus surviving slot $i$ of old group $d$.

Both are partitions. Use any fixed order of groups within a layer and of slots within a group. All permutations can be drawn before play. They determine all neighborhoods, independently of any decisions. There are $d^L a^{j-1}/d$ groups at layer $j$. Each arrival retires one label, counting the final singletons too, so there are $d^L$ arrivals and assigning each its retired label gives a perfect matching. No label occurs more than once per layer or more than once at the end.

The [greedy simulation and uniform slot argument](SHUFFLE.md) apply to either rule. A greedy policy can simulate any policy and maintain a superset of its matched labels. After conditioning on the past and the current decision, the new free slots form a uniform subset of their prescribed size. Thus we may track free indicators alone using an independent random ordering at each group. In that process the old groups in a block depend on disjoint collections of random orderings. Indeed the letter now to be deleted has been fixed throughout each of their ancestral groups and differs across the block. This independence concerns the slot process. The policy may use arbitrary memory.

Let $S_j$ be the free count just after serving a group in layer $j$, before retiring its last slot. Each group in a layer has the same law by induction. Write $\mu_j=\mathbb E S_j$ and $p_j=\mu_j/d$. With Mix the input count of the new group is binomial with parameters $d,p_j$. With Keep, conditionally on $S_j$ take independent variables
$$
 B_j\sim\operatorname{Bernoulli}(S_j/d),\qquad A_j\sim\operatorname{Bernoulli}(p_j).
$$
The first counts a free label retired from the group contributing $d-1$ survivors. The second counts a free label in the single added slot. Independence of the two old groups and their uniform orderings justify these laws. With $Z_j=A_j-B_j$ the Keep transition is
$$
 X_j=S_j+Z_j,\qquad S_{j+1}=(X_j-1)_+ .
$$
It gives a coupling of the successive one-group laws, in which $S_j$ cannot increase. The expected number of misses is the sum of the expected free retirements since the singletons take all remaining free labels. Hence the expected greedy ratio is
$$
 1-\frac1{d^2}\sum_{j=1}^L a^{j-1}\mu_j.
$$
Every randomized integral policy has expected ratio at most this value against the distribution. Averaging gives a fixed input with this bound for each policy. The supremum over policies therefore satisfies it too.

## The switch at half depth

Fix $0<q\le1$, choose $L=2d$ and put $t=\lfloor(1-q)d\rfloor$. Use Mix through the formation of layer $t+1$ and Keep thereafter. We compute the gap for this rule and maximize it over fixed $q$.

Put $b_j=(d-j)_+$, $q_j=b_j/d$, $D_j=\mu_j-b_j$. Replacing $\mu_j$ by $b_j$ in the ratio gives $F(d)$ by [geometric summation](SHUFFLE.md). In either transition the expected incoming free count is $\mu_j$ and at most one is taken, so $D_j\ge0$. For $j\le t$, with $p_0=1$, the fully mixed recurrence gives
$$
 0\le p_j-q_j=\frac1d\sum_{i<j}(1-p_i)^d\le(1-q)^d.
$$
The incoming count $W$ in layer $t+1$ is binomial with parameters $d,p_t$, also valid at $t=0$. Its mean differs from $b_t$ by $O(d(1-q)^d)$ and its variance is $dq(1-q)+O(1)$. Constants below may depend on fixed $q$.

Define
$$
 H_j=\mathbb E[S_j(S_j+1)]-b_j(b_j+1),\qquad V_j=\operatorname{Var}(S_j).
$$
Then $H_j=V_j+(2b_j+1+D_j)D_j\ge0$. Set $m=t+1$. Since $S_m=(W-1)_+$ and $S_m(S_m+1)=W(W-1)$,
$$
 H_m=dq(1-q)+O(1),\qquad D_m=O(d(1-q)^d).
$$
For the latter estimate, the correction at $W=0$ is $\Pr(W=0)\le(1-q)^d$. Also $\mathbb E(S_m-b_m)^4=O(d^2)$ by expanding the fourth moment of the sum of $d$ independent centered Bernoulli variables. Only single-index fourth powers and pairs of squares contribute, with bounded summands. The bounded shift of the mean and the truncation preserve this estimate.

## Accumulation of variance

For $j\ge m$, $X_j$ is a nonnegative integer, so $S_{j+1}(S_{j+1}+1)=X_j(X_j-1)$, even at zero. We have $\mathbb E Z_j=0$, $\mathbb E[S_jZ_j]=-V_j/d$ and $\mathbb E Z_j^2=2p_j(1-p_j)$. Consequently
$$
 H_{j+1}=H_j-2D_j+2p_j(1-p_j)-2V_j/d. \tag{1}
$$
In particular $\sum_{m\le j<d}D_j=O(d)$. Put $\rho=1-2/d$. Substituting for $V_j$ in (1) gives
$$
 H_{j+1}=\rho H_j-2D_j+2q_j(1-q_j)+E_j,\quad
 E_j=\frac2d\big[(2b_j+2-2q_j)D_j+aD_j^2\big]\ge0. \tag{2}
$$

Here are estimates for the errors in this recurrence. Write $Y_j=S_j-b_j$. For $m\le j<d$,
$$
 Y_{j+1}=\max(Y_j+Z_j,-b_{j+1}).
$$
Truncating below at a nonpositive number can only decrease the even powers. For $\ell=1,3$,
$$
 \mathbb E[Y_j^\ell Z_j]=-\operatorname{Cov}(Y_j^\ell,Y_j)/d\le0,
$$
since the product of the differences for two independent copies is nonnegative. Expanding and using $|Z_j|\le1$ gives $\mathbb E Y_{j+1}^2\le\mathbb E Y_j^2+1$ and
$$
 \mathbb E Y_{j+1}^4\le\mathbb E Y_j^4+6\mathbb E Y_j^2+4\mathbb E|Y_j|+1 .
$$
Thus $\mathbb E Y_j^4=O(d^2)$ and $\mathbb E|Y_j|^3=O(d^{3/2})$ through $j=d$.

For $m\le j<d$, let $\delta_j=\Pr(X_j=0)$. Truncation adds one on this event and changes nothing otherwise. Hence $D_{j+1}=D_j+\delta_j$. For the signed third moment it adds $(b_j^3-(b_j-1)^3)\delta_j$. The change before truncation has absolute value $O(\sqrt d)$ since
$$
 |\mathbb E(Y_j^2 Z_j)|\le(\mathbb E|Y_j|^3+\mathbb E Y_j^2\,\mathbb E|Y_j|)/d ,
 \quad |\mathbb E(Y_j Z_j^2)|\le\mathbb E|Y_j|,\quad |Z_j|\le1.
$$
Summing and using $b^3-(b-1)^3\ge b^2$ for integers $b\ge1$ gives
$$
 \sum_{m\le j<d} b_j^2\delta_j=O(d^{3/2}),\quad
 \sum_{m\le j<d} b_jD_j
 =D_m\sum_{m\le j<d} b_j+\sum_{m\le i<d}\frac{b_i(b_i-1)}2\,\delta_i
 =O(d^{3/2}).
$$
As $D_j=O(\sqrt d)$ through $j=d$ and $\sum_{m\le j<d}D_j=O(d)$, this proves $\sum_{m\le j<d}E_j=O(\sqrt d)$.

Iterate (2) to $d$. Replacing $\rho^{d-1-j}$ by one on the $D_j$ terms costs $O(\sqrt d)$ because $1-\rho^{d-1-j}\le2b_j/d$. It follows that
$$
 \begin{aligned}
 H_d+2\sum_{m\le j<d}D_j
 &=\rho^{d-m}H_m+\sum_{m\le j<d}2\rho^{d-1-j}q_j(1-q_j)+O(\sqrt d)\\
 &=d\left[e^{-2q}q(1-q)+\int_0^q 2x(1-x)e^{-2x}\,dx\right]+O(\sqrt d)\\
 &=dq e^{-2q}+O(\sqrt d).
 \end{aligned} \tag{3}
$$
Indeed $\rho^{b-1}=e^{-2b/d}+O(1/d)$ uniformly for $1\le b\le d$ as $d$ grows, the integrand has bounded derivative and its antiderivative is $x^2e^{-2x}$. The same weighted-error estimate and the exponentially small errors through layer $t$ give
$$
 \sum_{1\le j<d} a^{j-1}D_j=a^{d-1}\sum_{m\le j<d}D_j+O(\sqrt d).
$$

## Exhausting the surviving groups

For $j\ge d$, $D_j=\mu_j$ and $H_j=\mathbb E[S_j(S_j+1)]$. With $J(s)=s(s+1)(s+2)$, we have $J(S_{j+1})=X_j^3-X_j$. Expand and use $\mathbb E[S_j^2 Z_j]\le0$, $\mathbb E[S_j Z_j^2]\le\mu_j$ and $\mathbb E Z_j^3=\mathbb E Z_j=0$. This gives
$$
 \mathbb E J(S_{j+1})\le\mathbb E S_j^3+2\mu_j
 =\mathbb E J(S_j)-3\mathbb E S_j^2 .
$$
As $H_j\le2\mathbb E S_j^2$, summation yields $\sum_{j=d}^{2d}H_j=O(d^{3/2})$ from the third-moment bound at $d$ (extend the scalar recurrence by one step). The $H_j$ are nonincreasing here, so $H_{2d+1}=O(\sqrt d)$.

In (1) the terms following $-2D_j$ have combined absolute value at most $2H_j/d$ for $j\ge d$. Thus
$$
 2\sum_{j=d}^{2d} a^{j-d}D_j
 =\sum_{j=d}^{2d} a^{j-d}(H_j-H_{j+1})+O(\sqrt d)
 =H_d+O(\sqrt d).
$$
The last equality uses $H_{2d+1}=O(\sqrt d)$ and $(1-a)\sum_{j=d}^{2d} H_j=O(\sqrt d)$. Combining with (3) gives
$$
 \frac1{d^2}\sum_{j=1}^{2d}a^{j-1}D_j
 =\frac{q e^{-2q}}{2ed}+O(d^{-3/2}).
$$
This is the gap between $F(d)$ and the expected greedy ratio. The coefficient is largest at $q=1/2$ among these fixed switches, proving the claimed estimate.

## Strict improvement at each degree above two

There is also a direct comparison with $U_d$ in [the fully mixed calculation](LIMIT.md), requiring no large-$d$ estimate. Fix $d\ge3$ and use Mix until an incoming group has independent free indicators of common probability $p$. We can make $p>0$ arbitrarily small by taking sufficiently many layers, since $T(p)=p-[1-(1-p)^d]/d$ satisfies $0<T(p)<p$ on $(0,1]$ and its only fixed point is zero.

Make a single Keep transition. The outgoing slot probability before that transition is $u=T(p)=O_d(p^2)$. Let $R$ be the number of free survivors among the $d-1$ siblings kept together, of mean $(d-1)u$. On the event of exactly three incoming free slots, two remain free after service and both survive with probability $(d-2)/d$. Hence
$$
 \Pr(R=0)=1-(d-1)u+\mathbb E(R-1)_+
 \ge1-(d-1)u+\binom d3 p^3(1-p)^{d-3}\frac{d-2}{d}.
$$
The quadratic bound $(1-u)^{d-1}\le 1-(d-1)u+\binom{d-1}2u^2$ follows by integrating the second derivative bound twice. Also $u\le(d-1)p^2/2$ since $(W-1)_+\le\binom W2$ for a binomial incoming count $W$. Subtracting gives
$$
 \Pr(R=0)-(1-u)^{d-1}
 \ge\frac{(d-1)(d-2)^2}{6}p^3
 \left[(1-p)^{d-3}-\frac{3(d-1)^2}{4(d-2)}p\right].
$$
For $0<p\le1/(2d)$ the first term in brackets exceeds $1/2$ by Bernoulli's inequality. The second is at most $1/2$ since $3(d-1)^2\le4d(d-2)$. The independent extra slot is busy with probability $1-u$. Thus $\Delta=(1-u)[\Pr(R=0)-(1-u)^{d-1}]>0$ is the increase in the probability of an entirely busy child. The expected incoming count is unchanged, so its expected free count after service increases by exactly $\Delta$.

In the fully mixed sequence $p_i\ge1-i/d$ through step $d$, giving
$$
 0<p_d=\frac1d\sum_{i=0}^{d-1}(1-p_i)^d
 \le \frac1d\sum_{b=1}^d e^{-b}<1/d,\qquad
 0<p_{d+1}\le(d-1)p_d^2/2<1/(2d).
$$
Use Mix through formation of layer $d+2$, so this layer sees $p=p_{d+1}$. Use Keep for formation of layer $d+3$ and return to Mix thereafter. The map $T$ is nondecreasing, so all subsequent expected free counts are at least their fully mixed counterparts. At every depth $L\ge d+3$ this gives the ratio bound $R_L-a^{d+2}\Delta/d^2$, with $R_L$ from the [shuffled grid](SHUFFLE.md). The positive deduction is independent of $L$, so $I(d)<U_d$ for every $d\ge3$.

## Finite checks

The [checker](carry_check.py) verifies the Keep law at one child of two independent three-label parents using $26\,244$ weighted pairs of outcomes for each choice of priority and donor slot. It tests eight exact finite switch recurrences at $d=2,3,4$ and the one-step inequality at $p=1/d^3$ for $3\le d\le20$. These last values are test inputs. The reachable inputs used in the proof are $p_{d+1}$. The checker tests one-group laws and moment identities. It does not enumerate all policies or verify the asymptotics.
