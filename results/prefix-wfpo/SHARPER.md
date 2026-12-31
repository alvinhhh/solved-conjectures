# An eight-ninths bound for the same prefix problem

**Theorem.** Every finite approval profile admits a single ranking with justified representation and $8/9$-additive weak fractional Pareto optimality at every prefix.

We use the definitions and the two selection criteria of [the basic proof](BASIC.md), with the change $\delta=5/18$ in the initial optimization. The empty-ballot case is unchanged. Otherwise the arguments for (1)–(6), including the exact-quota JR proof, apply verbatim for any $0<\delta<1$. In particular the weights and ranking do not depend on the comparison committee or on the prefix being tested. We now replace (7)–(8) by a joint estimate.

Fix any prefix of size $k$. Recall $L=1/b$, $v_i=Lp_i\ge1$, $F=\sum_i\mu_i/v_i$, and let $U$ consist of all voters first represented at coverage steps of this prefix. Put $F_U=\sum_{i\in U}\mu_i/v_i$. Let $C_k$ be the number of coverage steps, $e_k=k-C_k$, and $d=1-C_k/L$. The total voter weight is $H=L(1-\delta+\delta F)$. The bound (4) says that every fractional size-$k$ committee has minimum improvement at most
$$
 \frac{C_k-\delta L F_U}{H}.
$$
It is enough to show
$$
 d+\frac{20}{81}F+\frac{5}{18}F_U\ \ge\ \frac{29}{81}.
 \tag{9}
$$
Indeed, subtract $C_k-\delta L F_U$ from $(8/9)H$ and divide by $L$ to get the left side of (9) minus $29/81$.

## Accounting for a single step

Let $u$ be the unrepresented mass immediately before a choice, $M=\sum_{i\ \mathrm{unrepresented}}\mu_i v_i$, and $h$ the newly represented mass. By (3),
$$
 Lh\ge M\ge u.
$$
Set $\kappa=1/5$. Define two nondecreasing functions on $[0,\infty)$ by
$$
 a(t)=\begin{cases}0&0\le t\le1,\\1-1/t&t>1,\end{cases}
 \qquad a_*(t)=a(t)+\kappa(1-a(t)).
$$
Write $\Delta G$ for the increase of $G_j=(L+e_j)r_j-j$ on this step.

* On a coverage step, $\Delta G\ge0$ by (6) and $\Delta G\ge Lh-1$. If $M>1$, then $1/L\le h/M$. Thus in both regimes $\Delta G/L\ge a(M)h$.
* On score step number $m$ among the score steps, $\Delta G/L=h-u/L+(m/L)h$. Put $z=1-a(M)$. We have $0<z\le1$ and $zh\ge u/L$. For $M\le1$ the latter is (3), and for $M>1$ we have $zh=h/M\ge1/L\ge u/L$. Therefore
$$
 \begin{aligned}
 \Delta G/L-a_*(M)h
 &= (1-\kappa)zh+(m/L)h-u/L\\
 &\ge (1-\kappa+m/L)zh-u/L\\
 &\ge (m/L-\kappa)u/L \ \ge\ -(\kappa-m/L)_+/L .
 \end{aligned}
$$

The total subtracted quantity on the score steps is at most $\kappa^2/2$, by integrating the decreasing function $(\kappa-x)_+$ from zero to infinity using the right endpoints $m/L$. If $u_k$ is the final unrepresented mass, the identity
$$
 d=G_k/L+(1+e_k/L)u_k
$$
leaves at least $u_k$ available for voters not yet represented.

## Integrating over the remaining voters

For this prefix alone, arrange intervals of lengths $\mu_i v_i$ consecutively on the positive axis. Start at zero with the voters still unrepresented at the end. Then take the newly represented groups in reverse chronological order, breaking ties within each group arbitrarily. On the interval of voter $i$ put $w(t)=1/v_i$. Set $w=0$ outside these intervals. Let $J$ be the union of the intervals for voters in $U$. Endpoints have no effect. Hence
$$
 \int_0^\infty w=1,\qquad
 \int_0^\infty w^2=F,\qquad
 \int_J w^2=F_U.
$$
The right endpoint of a nonempty group first represented at a step is precisely the pre-step $M$. Moreover the integral of $w$ over that group is $h$. Both functions $a$ and $a_*$ are nondecreasing and at most one. The step bounds and the final allowance for unrepresented voters therefore give, with $J^c$ taken in the positive axis,
$$
 d+\frac{\kappa^2}{2}\ \ge\
 \int_J a(t)w(t)\,dt + \int_{J^c} a_*(t)w(t)\,dt .
 \tag{10}
$$

Set $\lambda=5/8$, $B=20/81$ and $D=B+5/18=85/162$. For any $s\ge0$, completing the square gives
$$
 a(t)s+D s^2\ge\lambda s-\frac{(\lambda-a(t))_+^2}{4D}.
$$
The same right side bounds $a_*(t)s+B s^2$ from below. In fact
$$
 (\lambda-a_*)_+\le\frac{\lambda-\kappa}{\lambda}(\lambda-a)_+
 =\frac{17}{25}(\lambda-a)_+,\qquad
 (17/25)^2\le B/D=8/17 .
$$
To see the first comparison, it is immediate if $a\ge\lambda$. For $0\le a<\lambda$ use $1-\kappa\ge1-\kappa/\lambda$ in $\lambda-a_*=(\lambda-\kappa)-(1-\kappa)a$.

The common penalty has finite support. Its numerator integrates to
$$
 \int_0^\infty (\lambda-a(t))_+^2\,dt
 =\lambda^2+\int_1^{8/3}(1/t-3/8)^2\,dt
 =\frac54-\frac34\log(8/3).
$$
Here $\log(8/3)>49/50$, since $2\sum_{j=0}^3 (5/11)^{2j+1}/(2j+1)>49/50$ and the omitted terms of the logarithm series are positive. Equivalently integrate the first four terms of $2/(1-x^2)$ on $[0,5/11]$. Substituting $s=w(t)$, adding the quadratic terms in (10), and integrating gives
$$
 d+B F+\frac{5}{18}F_U
 \ge \frac58-\frac1{50}
      -\frac{81}{170}\left(\frac54-\frac34\log(8/3)\right)
 >\frac58-\frac1{50}-\frac{81}{170}\frac{103}{200}
 >\frac{29}{81}.
$$
This proves (9) simultaneously for every prefix of the chosen ranking. The interval arrangement is used only to analyze the prefix.

The new constant is a sufficient bound. The examples in [verify.py](verify.py) use the original weights. The [exact arithmetic check](ninths.py) verifies the rational comparisons in this supplement. The universal bound relies on the argument above.
