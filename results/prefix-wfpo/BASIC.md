# A universal additive bound for justified representation at every prefix

**Theorem.** Every finite approval profile has a ranking satisfying prefix-JR and $\varepsilon$-additive weak fractional Pareto optimality at every prefix for $\varepsilon=44/45$.

This answers the uniform-constant question in §7, printed page 18, of Patrick Becker and Fabian Frank, [Efficient and Proportional Approval Ranking](https://arxiv.org/pdf/2612.35194v1). We retain their Minimax-Coverage selection rule, including the test for a coverage step and the tie-break on newly represented voters. We change its initial welfare weights. The minimum coverage of our lottery need not be the optimal value of their minimax program. Their original analysis gives a profile-dependent bound strictly below one which can approach one. We need the extra information carried by the new weights and a quantitative estimate for near equality in the coverage count. The separate compatibility question for prefix-PJR and prefix-wPO is left open here.

Let $N$ be a nonempty finite electorate of equal-mass voters, $C$ the finite candidate set, $A_i\subseteq C$ the approvals of voter $i$, and $\mu_i=1/|N|$. The argument also works with positive real masses of sum one, using their sum to measure group sizes. Candidates with identical supporters are still distinct. A ranking orders all the candidates exactly once. Write $W_k$ for its first $k$ candidates. Justified representation (JR) at size $k\ge1$ means that no group of mass at least $1/k$ with a common approval remains entirely unrepresented. A fractional committee is a vector $x\in[0,1]^C$ of sum $k$. We must ensure
$$
 \min_{i\in N}\left(\sum_{c\in A_i} x_c-|A_i\cap W_k|\right)\le \varepsilon
$$
simultaneously for all $k$ and all such $x$.

If any voter approves nothing, the minimum is at most zero. In that case repeatedly choose a candidate covering the greatest mass of still unrepresented voters, breaking ties arbitrarily. The successive gains decrease weakly, so an unrepresented group of mass $1/k$ sharing an approval after $k$ steps would force at least one unit of mass to have already been represented, a contradiction. Assume throughout the remaining proof that every voter approves some candidate.

## 1. Weights and a supporting lottery

Set $\delta=9/182$. For a probability distribution $q$ on candidates, let $p_i=\sum_{c\in A_i}q_c$ and $b=\min_i p_i$. Choose $q$ maximizing
$$
 (1-\delta)\log b+\delta\sum_i\mu_i\log p_i.
 \tag{1}
$$
The uniform lottery gives finite value, and a maximizing sequence cannot have $b$ approaching zero. Compactness thus gives a maximizer with $b>0$.

There is a probability vector $\rho$ on the voters with $p_i=b$, extended by zero elsewhere, such that the weights
$$
 w_i=(1-\delta)\rho_i/b+\delta\mu_i/p_i
$$
give every candidate score $\sigma(c)=\sum_{i:c\in A_i}w_i\le1$. To see this, take a direction from $q$ to any other candidate lottery $q'$ with coverages $p'_i$. The right derivative of (1) is
$$
 \min_{j:p_j=b}\left((1-\delta)p'_j/b+\delta\sum_i\mu_i p'_i/p_i\right)-1 .
$$
It is nonpositive, since along a sufficiently short step the minimum coverage is attained among the current minimizers. Finite minimax, with rows indexed by these minimizers and columns by candidates, interchanges the maximum over $q'$ and the minimum over row mixtures. The resulting mixture $\rho$ proves the assertion. Moreover $\sum_c q_c\sigma(c)=1$, so every candidate with positive lottery probability scores one.

Use the quantities
$$
 L=1/b,\quad v_i=Lp_i\ge1,\qquad
 F=\sum_i\mu_i/v_i,\qquad H=\sum_iw_i=L(1-\delta+\delta F).
 \tag{2}
$$
In particular $0<F\le1$ and $H\le L$.

## 2. Ranking and score comparison

Immediately before choice $j+1$ write $r$ for the mass already represented and $t$ for the largest mass of unrepresented voters newly covered by any remaining candidate.

* If $jt>r$, choose one attaining $t$. Call this a coverage step.
* Otherwise maximize $\sigma(c)$ among the remaining candidates and, subject to that, maximize new coverage. Call this a score step.

Write $h$ for the actual new mass in this step. At either kind of step
$$
 Lh\ \ge\sum_{i\ \text{unrepresented}}\mu_i v_i\ \ge 1-r .
 \tag{3}
$$
Indeed the mean gain under $q$ is the middle sum divided by $L$. Already selected candidates have zero gain, because all their supporters are represented. If $r<1$, some remaining candidate with positive lottery probability attains at least this positive mean. It scores one, the maximum possible, so the secondary criterion on a score step gives at least this gain. A coverage step maximizes gain directly. When $r=1$, the mean and all possible gains vanish, even if no support candidate remains.

For completeness, $r>(j-1)t$ holds before any step, starting at $j=0$ when $t>0$. On a coverage step $r+h=r+t>jt$. On a score step $r\ge jt$ and either $h>0$ by (3) or $r=1,t=0$. As the maximum available gain cannot increase, this proves the induction. Since $r+t\le1$, we have $jt<1$ at each nonempty prefix with candidates remaining, which gives JR. The full set also has JR.

Fix a prefix of length $k$. Let $C_k$ be the number of coverage steps in it, $U$ the voters first represented on these steps, and
$$
 F_U=\sum_{i\in U}\mu_i/v_i .
$$
Order all candidates by decreasing score. At step $j+1$ at least one of the first $j+1$ in this order remains available. Thus at any score step the selected score is at least the corresponding ordered score. At a coverage step the ordered score is at most one, and the selected score includes the weights of all newly represented voters. These voters are disjoint across steps. Any fractional committee of size $k$ has total score at most the first $k$ ordered scores, whence
$$
 \sum_iw_i\left(\sum_{c\in A_i}x_c-|A_i\cap W_k|\right)
 \le C_k-\delta L F_U .
 \tag{4}
$$

## 3. Two consequences of many coverage steps

At a prefix of length $j$ with $e$ score steps, put
$$
 G_j=(L+e)r-j .
$$
Initially $G_0=0$. On a score step the increase is
$$
 (L+e+1)h-(1-r)\ \ge\ (e+1)(1-r)/L
 \tag{5}
$$
by (3). On a coverage step $j>0$, and inductively $(L+e)r\ge j$. Since $jh>r$, the increase $(L+e)h-1$ is positive. Thus $G_j$ is nonnegative and nondecreasing. Write $d=1-C_k/L$. For every $j\le k$,
$$
 0\le G_j\le G_k\le L-C_k=Ld .
 \tag{6}
$$

**The first gains control $F$.** Before reaching represented mass $1/9$, Cauchy–Schwarz and (3) give
$$
 Lh\ge (1-r)^2/F\ge 64/(81F).
$$
If $j$ is the first prefix reaching $1/9$ and is at most $k$, its represented mass $r$ therefore satisfies $j\le(81F/64)Lr$. Then (6) gives $Ld\ge Lr-j\ge Lr(1-81F/64)$. Dividing by the actual positive $Lr$ gives $1-81F/64\le d/r\le 9d$, because $d\ge0$. If the threshold is never reached by $k$, then $C_k/L\le r_k<1/9$, since $(L+e_k)r_k\ge k=C_k+e_k$. In both cases
$$
 F\ge \frac{64}{81}(1-9d).
 \tag{7}
$$

**Few voters can have been reached on score steps when $d$ is small.** Number the score steps $i=1,\ldots,e_k$ in order, writing $u_i$ for the unrepresented mass immediately before the step. From (5)–(6),
$$
 \sum_{i=1}^{e_k} i u_i\le L^2d .
$$
Also $u_i\le(4i/L)u_i+(1-4i/L)_+$. The sum of the positive parts is at most the integral from zero to infinity of $(1-4x/L)_+$, namely $L/8$, by monotonicity. Hence $\sum_i u_i/L\le4d+1/8$. The actual mass gained on score steps is at most $\sum_i u_i/L+d$, since $Lh-u_i$ is at most the increase of $G$ at that step. The final unrepresented mass is at most $d$ by $r_k\ge C_k/L$. As $v_i\ge1$, we get
$$
 F-F_U\le\mu(N\setminus U)\le 6d+1/8 .
 \tag{8}
$$

## 4. A constant independent of the profile

Combine (2), (7) and (8). The difference between the weight sum and the bound in (4), divided by $L$, is at least
$$
 \begin{aligned}
 d+\delta(F+F_U-1)
 &\ge d+\delta\left(128/81-128d/9-6d-1/8-1\right)\\
 &=295/13104>1/45.
 \end{aligned}
$$
The coefficient of $d$ vanishes for the chosen $\delta$. For clarity, divide by $H>0$. From (4) and $H\le L$,
$$
 \min_i\left(\sum_{c\in A_i}x_c-|A_i\cap W_k|\right)
 \le \frac{C_k-\delta L F_U}{H}
 \le 1-\frac{295}{13104}\frac LH
 \le \frac{12809}{13104}<\frac{44}{45}.
$$
The ranking was fixed before $k$ and $x$ were chosen.

This is an existence result. It does not require an exact polynomial-time implementation of the auxiliary logarithmic optimization. The argument makes no optimality claim about the constant.
