# Polynomial-size separation

The [fractional separation](SEPARATION.md) can be witnessed with $O(s^5)$ candidates and $O(s^{10}\log(2s))$ equal voters. In particular this gives the same size bounds for the [sharp integral examples](RATE.md) with $d=3s+1$, using the integral comparison described below. We modify the phase radii and the realization of candidate costs. All implicit constants are absolute, with no effort to make them small.

## 1. Slower decay of the radii

Keep the continuous transition and time formulas of the separation proof, with
$$
 n_i=i+19,\qquad w_i=20w/n_i,\qquad \epsilon=w/10^6 .
$$
Take the absolute rational $w>0$ sufficiently small. In place of the geometric oscillation estimate we have
$$
 \operatorname{osc}(h_i)\le\frac{w_i}{100n_i}.                  \tag{1}
$$
Indeed $16\epsilon\le w_1/2000$. In the induction the bound on the next oscillation, divided by $w_i/(100n_i)$, is at most $2/3+4000w$ since the added term is at most $2w_i^2$. This is less than $(20/21)^2$ for small $w$. Thus (1) follows, and $|h_{i+1}(x)-h_i(y)|\le w_i/(50n_i)$ for arbitrary phases. All slope and layer-order bounds and the flat mean balance follow as before.

The uniform surplus argument needs just one modification. For $i\ge2$,
$$
 \operatorname{Lip}(f_i)\le\operatorname{osc}(f_{i-1})\le16(2/3)^{i-2}
$$
by the derivative identity and averaging. Thus $\sum_{i\ge1}w_i\operatorname{Lip}(f_i)\le304w$. Also $\sum_i w_i^2\le21w^2$ by integral comparison. The supremum norm error in §2 of the separation proof is at most $304\epsilon w+21w^2$. Choose $w$ so this is at most $\epsilon\delta/2$ and choose a fixed rational $\lambda$ there as before. The expenditure of the last $s$ layers exceeds $s+5\lambda$.

## 2. Uniform margins and grid size

Use the notation of §3 of the separation proof. Consider a target event $(j,u)$ when the earlier layer $i<j$ is running. Put $a=w_i$ and condition further on $U_{i+1}=v$, exactly as there. We check the margins before taking a grid.

* Through the upper support endpoint $q$ of $U_i$, the mean lies below the price by at least $a/100$. The estimates on $\mathbb E U_{i-1}$ there need only $a\le w_{i-1}\le10a/9$. The one qualification is the bound on $v$ used to get the stronger estimate at the left boundary. When $w_{j-1}\le a/3$, the weaker bound $a/4$ is already enough even at $u=0$, by (2) of that proof. Otherwise $n_{j-1}<3n_i$. If also $u<w_{j-1}$, then $v\le u+\sum_{k=i+1}^{j-1}w_k\le a+2n_i a\le41w<1/4$, as needed.
* After $q$, if $j\ge i+2$, the margin is at least
$$
 \frac{a-w_{j-1}}2-\frac{a}{100n_i}-\frac{w_{j-1}}{50n_{j-1}}
 \ge \frac{a}{3n_i},
$$
since $a-w_{j-1}\ge a/(n_i+1)$. For $j=i+1$, after the last reset of the group the exact time gap suffices.

Take $m=\lceil A(s+1)^2\rceil$ midpoint cells of width $\eta=1/m$, with $A$ an absolute sufficiently large constant chosen after $w,\lambda$. Use the cell transition matrices of §4 there and evaluate the exact continuous time functions at the midpoints. Crucially the conditional checks require a coupling of at most two transitions. Condition on the midpoint $v$ at layer $i+1$. Its conditional past is independent of the later target by the reverse Markov property. In these one or two steps the midpoint and continuous phases differ by at most $2\eta$. The price of the target also uses just one transition, so its error is $O(\eta)$.

For current phase up to $q+2\eta$, the error in the conditional mean is $O(\eta/a)$. Indeed times are 2-Lipschitz, individual reset intervals are bounded by two, and the change of the reset indicator is confined to a band of width at most $4\eta$ under density at most $1/a$. Beyond $q$ by at most $2\eta$ the continuous mean increased by at most $4\eta$ from its value at $q$. Thus the margin in the first case remains at least $a/200$ because $\eta/a^2$ is uniformly as small as desired by increasing $A$. After $q+2\eta$ all those voters have reset and the error is only $O(\eta)$, leaving at least $a/(4n_i)$ in the second case for $j\ge i+2$.

The left boundary check above applies to all conditional midpoint values $v$ that can occur. Each reverse step moves a midpoint by at most $w_k+\eta$, so the only added error in the bound $41w$ is at most $s\eta$, harmless for large $A$. Thus the conditional bounds may be averaged. For $j=i+1$ and current phase past $q+2\eta$, or for an earlier event within the same layer as the target, the exact time gap applies on the grid. Consecutive event times and the gap from time zero are separated by at least $\eta/2$ by the slope and endpoint bounds. Hence the conditional mean for any future name before any earlier event is below its price by at least $\eta/2$ for large $A$.

The unconditional aggregate balance at any event has error $O(\eta)$, since its last stamp uses at most two adjacent layers, with uniform marginal density at the reset test. Similarly the total expenditure in the last $s$ layers has error $O(\eta)$ by the difference of the first and last means.

## 3. Rounding times and sampling

Take $M=B_0m^2$ with fixed integer $B_0\ge1000$ divisible by two and the denominator of $\lambda$. Round the prices one layer at a time. For event $(i,u)$ let $t$ be its prescribed grid time, and let $p$ be the conditional expected stamp in the preceding layer using the **already rounded** times, or zero for layer one. Take the nearest integer $k$ to $M\eta(t-p)$ and set
$$
 \widehat T_i(u)=p+\frac{k}{M\eta}.
$$
This directly approximates $t$ within $\eta/(2B_0)$, so no error accumulates. In particular all event times remain positive and ordered, and $k$ is positive since the first time is at least $\eta/2$ and subsequent individual interlayer intervals exceed $1/2$ before rounding. All rounded times are rational. The mean price and each individual pre-event balance change by at most $\eta/B_0$ per unit mass. The same bound applies to the expenditure $D$ on the last $s$ layers by telescoping.

For sufficiently large $A$ we have $D>s+4\lambda$ and mean balance $B<1/2+\lambda/(4s+2)$ just before each event. Use total mass $M$ and $k$ candidates for each event. As in §5 of the separation proof, use $b=d-s-1$ outside approvals chosen uniformly among $M(b/2+\lambda)$ outside candidates, independently of the name in each event of the ballot. Each target price per unit mass is at most two and the pre-event margin against every later event is at least $\eta/3$. The outside margin in mean balance per unit mass is at least $\lambda/(4s+2)\ge\eta/3$. The total number $N$ of candidates is $O(Ms)=O(s^5)$ by telescoping, and there are $E=(s+1)m$ events.

Apply the [simultaneous ballot sampling argument](SIZE.md), §§2–3, with time cushion $\gamma=\eta/100$ and accuracy $\gamma/(16(s+1))$. To check its hypotheses, the pre-event elapsed times are at most two, event windows are separated by at least $\eta/3$ between nominal times, and every ballot has exactly one name in each layer. Current names have test expectation one. For a later event or outside name its nominal supporter mass is the reciprocal of its per-unit price, respectively $k/(M\eta)$ or $(b/2+\lambda)/b$. Both prices are at most two. Thus even after adding the time cushion, the expectation is at most $1-(\eta/3-\gamma)/2\le1-2\gamma$. The same concentration and order proof gives
$$
 O\big(M(s+1)^2\eta^{-2}\log(4EN)\big)=O(s^{10}\log(2s))
$$
equal voters. The challenger uses only candidate counts and approvals per ballot, so all its gains remain unchanged after sampling.

For the integral claim at $d=3s+1$, add $MD-M(s+\lambda)$ new outside names, approved by no one. This is a nonnegative integer and preserves the count bounds. They cannot affect the supported prefix. Replacing every name in the last $s$ layers by all outside names now gains $2s-s=s$ for everyone. Equivalently, to keep every name supported, restrict the candidate set to the supported names of the sampled fractional election and fill any remaining vacancies after taking the first layer and these supported outsiders with arbitrarily retained later names. This gives at least $s$, hence exactly $s$ as a minimum by the integral upper bound.
