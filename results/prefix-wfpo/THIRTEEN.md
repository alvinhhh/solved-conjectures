# A uniform additive bound of thirteen fifteenths

**Theorem.** For every approval profile there is a ranking satisfying JR at every nonempty prefix such that no fractional committee of the same size improves every voter's utility by more than $13/15$ at that prefix.

This strengthens the constant for the same question of Becker and Frank, [Efficient and Proportional Approval Ranking](https://arxiv.org/pdf/2612.35194v1#page=18), §7. We use their Minimax-Coverage ranking rule. We choose the scores by a different objective that stops rewarding a voter's coverage once it exceeds a multiple of the smallest coverage. This argument concerns JR. The question about PJR and weak integral Pareto optimality is separate.

Use the [definitions of the basic proof](BASIC.md), allowing arbitrary positive voter masses $\mu_i$ that sum to one. In particular, the utility of voter $i$ for a fractional committee $x$ is the sum of $x_c$ over the candidates $c$ that $i$ approves. Each $x_c$ lies in $[0,1]$ and their sum equals the prefix length. As there, if any ballot is empty, use greedy coverage. The gain of that voter is zero for every challenger. Assume from now on that all voters have an approval.

## The objective

Set
$$
 E=\frac{13}{15},\qquad \gamma=\frac47,\qquad y=\frac{29}{60},\qquad \kappa=\frac29 .
$$
For $v\ge1$ put
$$
 g(v)=
 \begin{cases}
 \displaystyle\frac{(1-\gamma)(1-yv)}{1-E(v-1)}, &v\le1/y,\\
 0,&v>1/y,
 \end{cases}
 \qquad d(v)=(v-1)g(v).
$$
Here $1-E(1/y-1)=32/435>0$. Since $E-(1+E)y<0$, the function $g$ is continuous and nonincreasing, with $0\le g(v)\le31/140<\kappa$ and $vg(v)\le\kappa/y<1$. Also
$$
 E d(v)\le\kappa\gamma .
 \tag{1}
$$
For $1\le v\le1/y$, multiplying the difference $\kappa\gamma-E d(v)$ by $18900(1-Et)$ with $t=v-1$ yields $3393t^2-5707t+2400$. Its discriminant is $-2951$. Above the cutoff (1) holds directly.

For a lottery $q$ on the candidates let $p_i$ be the probability of an approval by voter $i$ and $b=\min_i p_i$. Choose a lottery with $b>0$ maximizing
$$
 \log b+\sum_i\mu_i G(p_i/b),\qquad
 G(v)=\int_1^v g(s)\,ds .
$$
The function $G$ is bounded, so comparison with the uniform lottery keeps $b$ bounded away from zero on a maximizing sequence. The maximum exists by compactness.

At this lottery put $a=b$, $v_i=p_i/a$, $g_i=g(v_i)$, $d_i=d(v_i)$ and
$$
 A=1-\sum_i\mu_i v_i g_i>0.
$$
Along a segment to a lottery with coverages $p'_i$, the right derivative is
$$
 A\min_{i:p_i=a}\frac{p'_i}{a}
   +\sum_i\mu_i g_i\frac{p'_i}{a}-1 .
$$
Indeed the derivative of $b$ is the minimum of $p'_i-a$ over the current minimizing voters. The chain rule uses the right derivative of $G$ at one. This expression is nonpositive in each direction. Since $A$ is positive, finite minimax on the minimizing voters and all candidates gives a probability vector $\rho$ supported on these voters for which
$$
 w_i=\frac{A\rho_i+\mu_i g_i}{a},\qquad
 \sigma(c)=\sum_{i:\,c\in A_i}w_i\le1\quad\text{for every }c .
$$
Here $A_i$ is voter $i$'s approval set. In detail, the minimum in the derivative can be taken over voter mixtures. Interchanging this minimum with the maximum over challenger lotteries gives a single mixture working for all pure candidates. The mean score under $q$ is $\sum_i w_i p_i=1$, so every candidate in its support has score one. The weights are nonnegative and their sum is
$$
 H=\frac{1-\sum_i\mu_i d_i}{a}>0.
 \tag{2}
$$

## Selecting the ranking

After $j$ choices write $r$ for the mass already represented, $u=1-r$, $t$ for the largest new mass available from a remaining candidate, and $M=\sum_{i\text{ unrepresented}}\mu_i v_i$. If $jt>r$, take a candidate covering mass $t$ and call this a coverage step. Otherwise maximize score, breaking ties by maximum new mass, and call this a score step. Resolve any further ties arbitrarily.

At either step the new mass $h$ satisfies $h\ge aM$. Indeed this is the mean new mass under $q$. If it is positive, some remaining candidate of score one attains at least that much, since previously chosen candidates have zero new mass. Also $M\ge u$. The maximum available new mass never increases. Starting with $t>0$, one has $r>(j-1)t$ whenever a candidate remains. On a coverage step $r+h=r+t>jt$. On a score step $r\ge jt$ and either $h>0$ or $r=1,t=0$. This proves the induction. Hence $jt<r+t\le1$ at a nonempty prefix with candidates left. No entirely unrepresented group of mass at least $1/j$ can have a common approval. The whole ranking also satisfies JR.

For the current prefix let $e$ be $a$ times the number of score steps, let $U$ consist of the voters first represented on coverage steps, and define
$$
 X=a\,(\text{number of coverage steps})-\sum_{i\in U}\mu_i g_i .
$$
Every fractional challenger has weighted utility gain at most $X/a$. To see this, order all scores decreasingly. Any fractional committee of size $j$ scores at most the sum of the first $j$ ordered scores. Each score step achieves at least the corresponding ordered score because enough candidates remain. At each coverage step the ordered score is at most one and the selected candidate scores at least $\sum_i\mu_i g_i/a$ over the voters newly represented then. These sets are disjoint. By (2) it suffices to prove
$$
 X+E\sum_i\mu_i d_i\le E .
 \tag{3}
$$

## A charge for each newly represented voter

Use $x_+=\max(0,x)$. For $0\le z\le1$ and $v\ge1$ we have
$$
 \begin{aligned}
 z-\gamma-g(v)+E d(v)&\le yv(z-\gamma)_+,\\
 (1-\kappa)z-\gamma+E d(v)&\le yv(z-\gamma)_+ .
 \end{aligned}
 \tag{4}
$$
For $z\le\gamma$, use $Ed(v)\le g(v)$ for the first inequality and (1) for the second. On $[\gamma,1]$ both sides are affine in $z$. At $z=1$ the first holds with equality up to the cutoff by definition of $g$, and above it follows from $yv\ge1$. The second follows there from $g(v)\le\kappa$.

Define
$$
 z(M)=1/\max(1,M),\qquad
 P(M)=y\int_0^M(z(s)-\gamma)_+\,ds,\qquad
 Q(e)=\tfrac12(\kappa-e)_+^2.
$$
In particular $0\le P(M)\le y\log(1/\gamma)$ by splitting the integral at $1$ and $1/\gamma$. If a step reduces $M$ by $m$, put $\Delta P=P(M)-P(M-m)$. By monotonicity, with $z=z(M)$ before the step,
$$
 \Delta P\ \ge\ y(z-\gamma)_+m .
$$
Thus $\Delta P$ pays for the sum of the right side of either inequality in (4), weighted by $\mu_i$ over the newly represented voters.

## The invariant

Write $V$ for the voters already represented. We maintain
$$
 ja\le(1+e)r,\qquad
 X+E\sum_{i\in V}\mu_i d_i+Q(e)+P(M)+eu-\gamma r
 \le \kappa^2/2+y\log(1/\gamma).
 \tag{5}
$$
Both hold initially. At a coverage step $jh>r$, so $j>0$ and $a\le(1+e)h$. In fact $a\le(z+e)h$, since for $M>1$ we have $a\le h/M$. This advances the first inequality. The change on the left of the second is
$$
 a-(e+\gamma)h+\sum_{i\text{ new}}\mu_i(-g_i+E d_i)-\Delta P\le0
$$
by the first inequality of (4).

On a score step set $e'=e+a$. We have $au\le zh\le h$ using $h\ge aM$ if $M\le1$, and $a\le h/M$ otherwise. Hence $(j+1)a\le(1+e)r+a\le(1+e')(r+h)$. Also
$$
 au\le ((1-\kappa)z+e')h+Q(e)-Q(e').
$$
Indeed the excess over $((1-\kappa)z+e')h$ is at most $(\kappa-e')au$ since $zh\ge au$ and $h\ge au$. This is at most $a(\kappa-e')_+\le Q(e)-Q(e')$, as is seen by squaring when $e'\le\kappa$ and by monotonicity otherwise. The change in the second left side of (5) is
$$
 au-(e'+\gamma)h+E\sum_{i\text{ new}}\mu_i d_i-\Delta P+Q(e')-Q(e)\le0
$$
by the second inequality of (4).

Finally, use $E\sum_{i\notin V}\mu_i d_i\le\kappa\gamma u\le\gamma u$ from (1) and drop the nonnegative terms in (5). Then
$$
 X+E\sum_i\mu_i d_i\le\gamma+\kappa^2/2+y\log(1/\gamma)<13/15 .
$$
For the last strict inequality set $s=3/11$. The series for $\log((1+s)/(1-s))=\log(7/4)$ gives the rational upper bound $2(s+s^3/3+s^5/(5(1-s^2)))$ by a geometric tail. Substitution leaves a margin greater than $1/20000$. This proves (3) at every prefix with the same ranking. Since $H>0$, no challenger can improve every utility by more than $E$.
