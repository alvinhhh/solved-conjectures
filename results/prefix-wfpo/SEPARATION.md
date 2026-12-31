# A separation for fractional challengers at every long ballot length

There exists an absolute constant $\lambda>0$ with the following property. For any integer $s\ge1$ and $d\in\{3s,3s+1,3s+2\}$ there is a finite equal-voter election with exactly $d$ approvals per ballot. Every run of sequential Phragmén reaches the same committee at a specified prefix size. A single same-size fractional challenger has common gain at least
$$
 \begin{cases}
  s-1/2+\lambda/2 & d=3s,\\
  s+2\lambda & d=3s+1,\\
  s+4\lambda & d=3s+2 .
 \end{cases}
$$
In particular, for every $d\ge3$ the fractional supremum exceeds the [exact integral maximum](RATE.md) by an amount bounded away from zero independently of $d$. This statement concerns a fractional challenger to the rule's integral outcome. No estimate on election size is intended.

The construction keeps one approved winner per voter in each of $s+1$ layers. We want to pay strictly more than $s$ per unit mass in the last $s$ layers while keeping aggregate unspent balance at most $1/2$ per unit mass. The surplus must stay positive uniformly as $s$ increases. For this purpose we mix the phase of each voter over successively narrower neighborhoods, and adjust the event times to cancel the resulting change in aggregate balances.

## 1. Reflected transitions and a flat total balance

Let $w_i=w(9/10)^{i-1}$ for $i\ge1$ with $0<w<10^{-5}$, and set $\epsilon=w/10^6$. We will take $w$ small independently of $s$. First define a continuous distribution of phase paths. The first phase $U_1$ is uniform on $[0,1]$. For $i\le s$, conditional on $U_i=v$, add a fresh uniform displacement in $[-w_i,w_i]$ and reflect at zero or one if needed to obtain $U_{i+1}$.

For a radius $a$, write $P_a f(v)$ for the mean of $f$ after this transition from $v$. At $x\in[0,1]$ the transition density, up to endpoints, is
$$
 \frac{\mathbf1_{\{|x-v|\le a\}}+\mathbf1_{\{x+v<a\}}+\mathbf1_{\{x+v>2-a\}}}{2a}.
$$
It is symmetric. Thus all phases are uniform, and the reverse transitions have the same kernels. The density on its support is between $1/(2a)$ and $1/a$. The displacement of the mean is
$$
 d_a(v)=(P_a\mathrm{id})(v)-v
 =\frac{(a-v)_+^2-(a-1+v)_+^2}{2a}.
$$

Use the averaging operator of the ballot-length proof,
$$
 Kf(u)=e^u\left(\int_0^1 f(v)\,dv-\int_0^u e^{-v}f(v)\,dv\right).
$$
Its kernel is nonnegative, integrates to one and is bounded below by $1-e^{-v}$ and above by $e$. The common lower density has mass $1/e$, so
$$
 \operatorname{osc}(K f)\le(1-1/e)\operatorname{osc}(f)
 \le (2/3)\operatorname{osc}(f),
$$
where oscillation is maximum minus minimum.

Let $f_1$ be the tent of height 16 on $[3/4,7/8]$ with peak at $13/16$, zero elsewhere. Set
$$
 h_1=\epsilon f_1,\qquad
 h_{i+1}=K(P_{w_i}h_i+d_{w_i}),\qquad T_i(u)=i-1+u+h_i(u).
$$
We have $\operatorname{osc}(h_i)\le w_i/1000$ for every layer. The base case is immediate. Indeed $\|K d_a\|_\infty\le e a^2/3$ by the displayed displacement formula, so the next oscillation is at most $(2/3)w_i/1000+2e w_i^2/3\le w_{i+1}/1000$. Also $h_{i+1}(0)=\bar h_i$, where a bar denotes integration over the phase interval. Hence for all $u,v$,
$$
 |h_{i+1}(u)-h_i(v)|\le w_i/500.                              \tag{1}
$$
Write $L_1=T_1$ and $L_{i+1}(u)=T_{i+1}(u)-P_{w_i}T_i(u)$ for the mean interval paid by an event group. Differentiating gives $T'_{i+1}=L_{i+1}$. These derivatives are between $1/2$ and 2 by (1) and $|d_{w_i}|\le w_i/2$. The first layer satisfies the same bounds wherever differentiable. In fact each individual interlayer interval is at least $1-w_i-w_i/500>1/2$ by the support of the transition.

Each voter resets at $T_i(U_i)$ in layer $i$. Layers are ordered since $h_i(1)=\bar h_i$ for $i\ge2$ by integrating the identity $(Kf)'=Kf-f$, and $T_1(1)=1<T_2(0)$. The mean balance in layer one just before phase $u$ equals $T_1(u)-\int_0^u T_1$. It is at most $1/2$ because for $u\le7/8$ the loss $(1-u)^2/2$ from $1/2$ dominates $16\epsilon$, and for $u>7/8$ the perturbation is negative. At phase $u$ of layer $i+1$ the mean balance is exactly
$$
 T_{i+1}(u)-\bar T_i-\int_0^u L_{i+1}(v)\,dv=1/2.
$$
Indeed at zero this holds by the initial value of $h_{i+1}$, and the derivative vanishes. The balance in the gap following layer one increases to $1/2$.

## 2. A surplus uniform in the number of layers

Set $f_{i+1}=K f_i$. All $f_i$ are between zero and 16, with Lipschitz constant at most 256 by the derivative identity. Since $\bar f_1=1$, we have $f_2(u)=e^u$ up to $3/4$ and $f_2(u)\ge e^{3/4}-1>1$ thereafter. Thus $f_2(u)>1$ for $u>0$. Positivity of the kernel for $v>0$ gives $\min f_3>1$. The number
$$
 \delta=\min\{\bar f_2-1,\min f_3-1\}
$$
is positive and $\bar f_i\ge1+\delta$ for $i\ge2$.

Both averaging operators contract the supremum norm. Since $\|P_a f_i-f_i\|_\infty\le256a$, we have
$$
 \|h_{s+1}-\epsilon f_{s+1}\|_\infty
 \le \sum_{i=1}^s(256\epsilon w_i+e w_i^2/3)
 \le 2560\epsilon w+6w^2 .
$$
Take a fixed rational $w$ small enough that this is at most $\epsilon\delta/2$. Total expenditure per unit voter mass in layers two through $s+1$ telescopes to
$$
 \bar T_{s+1}-\bar T_1\ge s+\epsilon\delta/2 .
$$
Fix a rational $0<\lambda<\min(1/8,\epsilon\delta/10)$.

## 3. An event group stays below its price

Conditional on a future phase $U_j=u$ with $j\ge2$, let the price per unit supporter mass be $L_j(u)$. It satisfies
$$
 L_j(u)\ge1-d_{w_{j-1}}(u)-w_{j-1}/500.                       \tag{2}
$$
We prove that the mean balance per unit mass of this group stays strictly below that price before its event. We give uniform margins away from the last stretch when all its supporters have already reset in layer $j-1$.

Fix an earlier layer $i<j$ and put $a=w_i$. Condition further on $U_{i+1}=v$, taking $v=u$ if $j=i+1$. By the reverse Markov property the past is governed by this phase alone. The support of $U_i$ is the interval $[p,q]=[(v-a)_+,\min(1,v+a)]$.

For $i\ge2$, at phase $p$ the group's conditional mean balance is at most
$$
 1+p-\mathbb E[U_{i-1}\mid U_{i+1}=v]+w_{i-1}/500.
$$
Up to $p$ this is an upper bound as there has been no reset in the layer. From $p$ to any phase $x\le q$, elapsed time increases by at most $2(x-p)$, while at least $(x-p)/(2a)$ of the group resets, losing at least $1/2$ each. Thus the same upper bound persists through $q$.

Here are useful estimates on the expectation, still conditional on $v$. Write $b=w_{i-1}=10a/9$. We have $\mathbb E U_i-p\ge a/2$ by the mean displacement formula, and
$$
 \mathbb E U_{i-1}=\mathbb E U_i+\mathbb E d_b(U_i)
 \ge\mathbb E U_i-b^2/(6a)
$$
by integrating the negative part against density at most $1/a$. This gives $\mathbb E U_{i-1}-p\ge a/4$. For $v\le1/4$ the stronger bound $a/2+a/32$ holds. In that case $d_b$ is nonnegative on the support. For $v\ge a/2$ in this range, $\mathbb E U_i-p\ge5a/8$ already. For $v<a/2$, the probability of $U_i\in[0,a/2]$ is at least $1/4$, and there $d_b\ge a/8$.

If $u\ge w_{j-1}$ then (2) is at least $1-a/500$, and the first estimate suffices. If $u<w_{j-1}$ then
$$
 v\le u+\sum_{k=i+1}^{j-1}w_k\le10a<1/4,
$$
so the stronger estimate suffices even against $1-a/2-a/500$. In either case the conditional balance through phase $q$ is below $L_j(u)$ by at least $a/100$.

For $i=1$ we get the same margin. If $p<1/2$, then $q\le1/2+2a$, so even the time itself is small enough. Otherwise the time at $p$ is at most $1-a+16\epsilon$, and each first reset removes at least $1/2$. The same density bound applies between $p$ and $q$.

After phase $q$, the conditional balance through the end of layer $i$ is at most
$$
 T_i(1)-\mathbb E T_i(U_i)\le 1-a/2+a/1000 .
$$
For $j\ge i+2$, (2) is at least $1-0.9a(1/2+1/500)$, leaving more than $a/100$ of slack here too. These bounds can be averaged over $v$ even though $q$ depends on $v$. For $j=i+1$ there is just one $v$. After $q$ the group has completed all preceding resets, so the price minus the mean equals the remaining time to its own event. The same identity holds within layer $j$ up to that event. For a first-layer group without previous resets the identity holds directly.

## 4. Passing to a finite profile

Fix $s$ and use midpoint phases of a uniform grid of cell length $\eta=1/n$. Replace each transition by the matrix whose entry from cell $I$ to cell $J$ is
$$
 \eta^{-1}\int_I P_{w_i}\mathbf1_J(v)\,dv .
$$
These matrices are symmetric and stochastic. They have rational entries since the kernel is a sum of constants on polygons with rational vertices. Use the uniform initial distribution. Take the same times evaluated at grid midpoints, and recompute $L_j$ from the discrete conditional law, and $D$ as the expenditure per unit mass after layer one.

For clarity, the continuous estimates transfer uniformly as $n$ increases with $s$ fixed. A reverse chain conditional on a specified midpoint can be coupled to a continuous one starting there. At each step refresh the discrete phase uniformly in its cell, add the same uniform displacement to both chains, reflect both, and round only the discrete output to a midpoint. Reflection is 1-Lipschitz, so after $k$ steps the discrepancy is at most $k\eta$. An unconditional coupling starts with discrepancy at most $\eta/2$. All elapsed times change by $O_s(\eta)$ when the identity of the last reset layer is unchanged. Just before phase $x$ in layer $i$, this identity depends only on whether $U_i<x$. The two indicators can differ only within $(s+1)\eta$ of $x$, a set of probability $O_s(\eta)$ by the bounded conditional density when conditioning on $U_j=u$, $j>i$, or by uniformity without conditioning. The same estimates apply to the expenditure and conditional prices. Thus the pre-event means and prices differ by $O_s(\eta)$, uniformly over grid events.

For $j=i+1$, handle the small-gap case explicitly. Up to $q$ the continuous margin is $a/100$, and it remains at least $a/100-4\eta$ through phase $\min(1,q+2\eta)$ by the bound on time increments. Beyond that phase every conditional discrete voter has already reset, by the one-step coupling. The discrete price gap then equals the exact positive time remaining to the target. The same identity applies within the target layer. Ordered midpoint times are strict even at shared layer endpoints.

Consequently we can take $n$ large, and then perturb the finitely many times to positive rationals. Recompute the prices and $D$ once more. By continuity preserve strict event order, positive prices, strict exclusion of all future groups at earlier pre-event times, and
$$
 D>s+4\lambda,\qquad B<1/2+\lambda/(2s+1)
$$
for every pre-event aggregate balance $B$ per unit mass. At times between purchases the balances only increase.

## 5. Candidates and the fractional comparison

Put $b=d-s-1$ and $m=b/2+\lambda$. Choose a positive integer $M$ so every $M\eta L_j(u)$ and $Mm$ is an integer and $Mm\ge b$. Use mass $M$ of the discrete paths. Introduce $M\eta L_j(u)$ distinct unit-cost names per event and $Mm$ outside names. Split each path uniformly and independently over one name in each of its events and a $b$-subset of the outside names. All resulting ballots have exactly $d$ names. All masses are rational, so scaling and cloning yield ordinary equal voters.

As in the ballot-length construction, a single event name sees its conditional path distribution with total supporter mass $1/L_j(u)$. It is first affordable at its event. The current event names have disjoint supporters. At every event each outsider has balance
$$
 bB/m<1,
$$
since $b\le 2s+1$. The event order therefore holds for every resolution of ties.

At the end of all layers keep the first layer in full. Drop fraction $\tau=\min(1,m/D)$ of each later name, and take fraction $\xi=\min(1,D/m)$ of each outsider. This preserves size since $\tau MD=\xi Mm$. All voters gain $\xi b-\tau s$, a nondecreasing function of $D$. At $D=s+4\lambda$ its values for $d=3s,3s+1,3s+2$ are respectively
$$
 s-\tfrac12+\frac{(3s-2)\lambda}{s+4\lambda},\qquad
 s+\frac{3s\lambda}{s+4\lambda},\qquad
 s+\frac{(6s+4)\lambda}{s+1/2+\lambda}.
$$
The last expression uses $s+4\lambda<s+1/2+\lambda$ and $b=2s+1$. These bounds imply the three claims, since $s\ge1$ and $0<\lambda<1/8$.
