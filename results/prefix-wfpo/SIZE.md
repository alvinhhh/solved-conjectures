# Polynomial-size witnesses for the ballot-length bound

**Proposition.** For each integer $s\ge1$ the [exact length construction](RATE.md) can use $O(s^6)$ candidates and $O(s^{11}\log(2s))$ equal voters. Every ballot has $3s+1$ approvals. The same committee at the same prefix size is forced for all tie choices and one replacement improves every voter by $s$.

We give existence bounds only. We first ensure explicit positive margins on a finite grid, then sample entire ballots. The key is to bound the clock error once per layer even when the simultaneous purchases in an event separate.

## 1. A grid uniform in the requested improvement

Use the tent from §2 of the construction. Take $m=\lceil A(s+1)\rceil$, $w=1/m$, $\eta=w^2$ and $\varepsilon=cw$, with an absolute sufficiently small $c>0$ followed by an absolute sufficiently large $A$. In each bin use $m$ midpoint phases instead of $m^2$. Keep the same transition, phase distribution and functions $f_j$.

The integral operator in §2 preserves constants and has nonnegative kernel, so all $f_j$ are bounded between zero and 16. Their Lipschitz constants are at most 256 by the tent and $f_j'=f_j-f_{j-1}$ for $j\ge2$. Moreover, $f_2(v)>1$ for $v>0$. The kernel is strictly positive for $v>0$, so $f_3>1$ on the entire compact interval. Define $f_3$ for this estimate even when $s=1$. Thus
$$
 \delta=\min\{\bar f_2-1,\min_{[0,1]} f_3-1\}>0,\qquad
 \bar f_{s+1}\ge1+\delta.
$$
All constants in the error estimates in §§3–5 of the construction are now absolute. In detail, the estimate for $D$ compares just the first and last layers. The balance in any later layer uses a difference of two adjacent times and the midpoint error for the preceding layer. The latter depends only on its Lipschitz constant, since the constant term integrates exactly. The partial-bin error is bounded by the oscillation of the preceding time in the bin times $w$. The conditional estimates in §5 use the exact transition powers, at most two bounded perturbations per difference, and a lower bound $1/2$ for a reset interval after layer one. No estimate sums a layer error over $s$.

Take the times from §2 and round them to the nearest multiple of $\eta/100$. Before rounding every layer increases at slope at least $1/2$ in the sense of differences. The endpoint identities give consecutive grid event gaps at least $\eta/2$, also from zero to the first event. After rounding the gaps are at least $\eta/3$. The event order stays fixed. Every individual balance per unit mass immediately before an event changes by at most $2\eta/100$, because it is a difference of two times. The same estimate holds for each conditional mean, for each $L_j(u)$ and for $D$ by telescoping. In what follows all times and expenditures are the rounded ones.

By (4) and the first bound of (5) we get
$$
 D\ge s+\delta\varepsilon/2,\qquad
 \frac{D}{2s}-B\ge\frac{\delta c w}{4s}-Cw^2\ge w^2
$$
at each pre-event time, taking $A$ sufficiently large since $1/(sw)\ge A$. Here and below $C$ denotes an absolute constant. For a future event its conditional mean balance at every earlier event is at least $\eta/3$ below its required $L_j(u)$. Indeed, in the older bins checked in §5 the smallest displayed margin is at least $w/8-C(\varepsilon+\eta)\ge w/16$ for small $c$ and large $A$. Times between these bins are controlled by the next checked pre-event value since there is no group reset in between. Once all members have reset in the preceding layer, the gap is the remaining time to their event, at least $\eta/3$. This last estimate also covers the first layer for a future first-layer event.

Use total mass $M=200m^5$. Conditional previous times have denominator dividing $200m^3$ by the one-step reverse transition and the rounding grid. Thus each $M\eta L_j(u)$ is a positive integer. Also $MD\ge2s$ is an integer. Introduce the event names and outside names and split the paths as in §6. There are $E=(s+1)m^2$ events. The sum of all event expenditures per unit mass is the expected final reset time, at most $s+2$, so the total number $N$ of candidates is at most $2M(s+2)$.

## 2. Testing balances on sampled ballots

Put $\gamma=\eta/100$ and $b=\gamma/(16(s+1))$. Call the rounded schedule nominal. At each event with time $t$, for each ballot let $\lambda$ be its last nominal reset time in strictly earlier events, or zero if absent. For each name still available just before the event, define a test value on this ballot. It is zero if the name is disapproved. Otherwise use
$$
 M(t-\lambda)\quad\text{for a current name},\qquad
 M(t-\lambda+\gamma)\quad\text{for any later or outside name}.
$$
The extra time in the second test makes it robust to small changes in earlier purchases. Use the finite distribution of split ballots obtained by dividing their masses by $M$.

Every test value is in $[0,3M]$. In fact, in the nominal schedule each path resets once per layer, stays in one bin, and has consecutive reset gaps and initial time bounded by two. After its last reset it waits at most the width of that layer, also at most two. For a current name the test expectation is exactly one. For a future event name with expenditure $L=L_j(u)\le2$ the supporter mass is $1/L$. Its expectation is at most
$$
 1-\frac{\eta/3-\gamma}{L}\le1-2\gamma .
$$
For an outside name the expectation is $(2s/D)(B+\gamma)\le 1-2\gamma$ by the outside margin above and $D\le s+2$.

Take $n$ independent ballots, each assigned mass $M/n$. It is possible to have every sample average within $b$ of its expectation with
$$
 n=\left\lceil 12M b^{-2}\log(4EN)\right\rceil .
$$
Indeed, if $Z$ is a test value and $Y=Z-\mathbb E Z$, then $|Y|\le3M$ and $\mathbb E Y^2\le3M\mathbb E Z\le3M$. For $\theta=b/(6M)$, using $e^u\le1+u+u^2$ on $[-1,1]$ gives $\mathbb E e^{\pm\theta Y}\le e^{3M\theta^2}$. Markov's inequality applied to the two exponential moments of the sum bounds the failure probability per test by $2e^{-nb^2/(12M)}$. A union bound over at most $EN$ tests gives failure probability at most $1/2$. Fix a successful sample.

## 3. The election follows the event order

We prove that every name in layer $j$ is purchased within $4jb$ of its nominal time, with no change in the order of the events. Set $R=4(s+1)b=\gamma/4$. These windows are disjoint for distinct events and occur after time zero.

Induct in nominal event order. A current name has sampled supporter mass $q\ge (1-b)/2\ge1/4$, by its first test and $t-\lambda\le2$. Each supporter resets exactly once in each earlier layer and has no earlier reset in its current layer. Its last reset therefore differs from $\lambda$ by at most $4(j-1)b$. Using those actual resets, the time at which the name would be affordable if left undisturbed differs from $t$ by at most
$$
 b/q+4(j-1)b\le 4jb .
$$
Here the first term is the error of its nominal balance divided by its accrual rate and the second bounds the displacement of the supporters' weighted mean last reset. Current names have disjoint supporter sets, so their purchases cannot delay one another.

No later or outside name can intervene. Even at $t+R$, ignoring all resets within the current event, its supporters have accrued at most their nominal elapsed times plus $2R\le\gamma$ each, per unit mass. The second test bounds their total by $1-2\gamma+b<1$. At any earlier instant since the preceding event ended the same bound holds, and actual resets only decrease balances. This proves the induction for all tie policies.

The sample uses $O(s^{11}\log(2s))$ voters because $M=O(s^5)$, $b^{-1}=O(s^3)$ and $EN=O(s^9)$. Rescale their common mass to one. The forced prefix contains exactly all layer names. As every sampled ballot still approves one per layer and $2s$ outside, exchanging the last $s$ layers for all outsiders gives the claimed common gain.
