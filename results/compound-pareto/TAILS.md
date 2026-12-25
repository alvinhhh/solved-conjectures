# When dispersion reverses the tail order

[Question and sources](README.md) · [Explicit counterexample](PROOF.md)

The proposed (SD) comparison says that if $\theta$ is majorized by $\eta$ then $\sum_i\eta_i Y_i\le_{\mathrm{st}}\sum_i\theta_iY_i$. The relation $\le_{\mathrm{st}}$ requires the corresponding inequality of upper-tail probabilities at every threshold. We give an eventual comparison in either direction at tail index one.

Consider independent copies $Y_i$ of $Y=\sum_{j=1}^N Z_j$, with $N$ a nonnegative integer count independent of iid standard Pareto jumps $\Pr(Z>t)=1/t$ for $t\ge1$. Each copy has its own independent count and its own jumps. Assume $\mathbb E N^3<\infty$ and write $m=\mathbb E N>0$, $v=\operatorname{Var}N$. For a fixed finite vector of nonnegative weights $a$, write $W=\sum a_i$, $Q=\sum a_i^2$ and take $0\log 0=0$.

**Tail expansion.** As $t\to\infty$,
$$
\Pr\left(\sum_i a_iY_i>t\right)=
\frac{mW}{t}+
\frac{[m^2W^2+(v-m)Q]\log t
-\sum_i a_i[m^2W+(v-m)a_i]\log a_i}{t^2}
+o(t^{-2}).
$$

Suppose $\theta$ is majorized by $\eta$, with the same total weight, and the vectors are not permutations of each other. The sum with weights $\eta$ has a **larger** upper tail at every sufficiently large threshold if $v>m$. It has a **smaller** upper tail there if $v\le m$. Indeed, $\sum a_i^2$ strictly increases under this spread. When $v=m$, the log coefficient is unchanged and strict convexity of $x\log x$ on $[0,\infty)$ decides the comparison. This gives an eventual comparison for each fixed pair. It does not assert stochastic order at all thresholds when $v\le m$.

In particular the count with generating function $((1-q)/(1-qz))^\alpha$, $\alpha>0$, $0<q<1$, has $m=\alpha q/(1-q)$ and $v-m=\alpha q^2/(1-q)^2>0$. All moments are finite. The jump law belongs to $\mathcal H$ and $\mathcal H^*$ because $x\mapsto\min(1,x)$ is concave and subadditive for $x>0$. Thus **every** such negative binomial count violates the proposed comparison, even with the same jump distribution throughout. For $\eta=(1,0)$ and $\theta=(1/2,1/2)$ the leading difference is $(v-m)\log t/(2t^2)$.

Taking $\eta=(9/10,1/10)$ also gives a strict reversal eventually, so allowing only positive weights in (SD) does not repair sufficiency. This is a claim for Pareto jumps of index one. The necessity direction of the original question is discussed [separately](PROOF.md).

## Fixed jumps

By scaling the threshold and weights together, it suffices to handle weights in $[0,1]$. The displayed expansion transforms as stated since the sum of the coefficients multiplying $\log a_i$ is $m^2W^2+(v-m)Q$.

First fix $k$ independent terms $X_i=c_i Z_i$, $0<c_i\le1$. Zero weights can be omitted. Put $s=\sum_i c_i$. We show
$$
\Pr\left(\sum_{i=1}^k X_i>t\right)
=\frac{s}{t}+
\frac{\sum_{i\ne j} c_i c_j\log(t/c_j)+e_t}{t^2},
\qquad e_t\to0,\qquad |e_t|\le C k^3
$$
for $t\ge 4$, with an absolute constant $C$. The sum over pairs is ordered. The empty case is immediate.

Write $R_i=\sum_{j\ne i}X_j$ and $A_i=\{X_i>t/2,\ \sum X_j>t\}$. Conditioning on $R_i$ gives
$$
 \Pr(A_i)=\frac{c_i}{t}+\frac{c_i}{t^2}\mathbb E g_t(R_i),
\qquad g_t(r)=
\begin{cases}tr/(t-r)&0\le r\le t/2,\\t&r>t/2.\end{cases}
$$
The function is 4-Lipschitz, vanishes at zero and tends pointwise to the identity. Consequently
$$
|g_t(x+y)-g_t(x)-g_t(y)|\le8\min(x,y)
$$
for nonnegative arguments. Add the summands one at a time, using $\min(\sum x_i,y)\le\sum\min(x_i,y)$. The resulting absolute error is bounded by eight times a sum of pairwise minima. Each has expectation at most $1+\int_1^\infty u^{-2}\,du=2$ by independence. Dominated convergence therefore gives
$$
\mathbb E g_t(R_i)=\sum_{j\ne i}\mathbb E g_t(X_j)+o(1)
$$
for fixed $k$, with absolute error $O(k^2)$ uniformly. Direct integration gives
$$
\mathbb E g_t(X_j)
=c_j\int_{c_j}^{t/2}\frac{t\,dx}{x(t-x)}+2c_j
=c_j\bigl[\log((t-c_j)/c_j)+2\bigr].
$$
Replacing $t-c_j$ by $t$ in the logarithm costs $O(1/t)$ per term.

For $i\ne j$, $\Pr(A_i\cap A_j)=4c_i c_j/t^2$ exactly. In the union formula, these pair subtractions cancel all the constant terms $2c_i c_j/t^2$ from the ordered sum. The two successive Bonferroni bounds leave an error at most $8\binom{k}{3}/t^3$.

## Exceedances with no term above half the threshold

Write $B=\{\sum X_i>t,\ \max X_i\le t/2\}$. For fixed $k\ge2$ and $0<\varepsilon<1/4$, either two terms lie in $((1/2-\varepsilon)t,t/2]$ or the sum after removing the largest two exceeds $\varepsilon t$. In the latter case at least three terms exceed $\varepsilon t/k$. Thus
$$
 \Pr(B)\le C k^2 \varepsilon^2/t^2+O_{k,\varepsilon}(t^{-3}).
$$
Taking the upper limit in $t$ and then sending $\varepsilon$ to zero proves $t^2\Pr(B)\to0$.

For a bound uniform in $k$, put $V_j=X_j\mathbf1_{\{X_j\le t/2\}}$. We have $\mathbb E V_j=c_j\log(t/(2c_j))\le 1+\log t$ and $\mathbb E V_j^2\le t/2$. If $k(1+\log t)\le t/4$, Chebyshev gives
$\Pr(\sum_{j\ne i}V_j>t/2)\le 8k/t$.
On $B$ some $X_i>t/k$, while the remaining $V_j$ sum to more than $t/2$. Independence and a union bound give $\Pr(B)\le8k^3/t^2$. In the other case $t^2/k^3\le 64(1+\log t)^3/t$ is bounded on $[4,\infty)$, so the trivial probability bound suffices. For $k\le1$ the event is empty. This proves the claimed uniform error estimate.

## Averaging

Condition on the independent counts $N_i$. Use $N_i$ copies of each positive weight $a_i$ as the list of $c_j$. The bound just proved is integrable since $k\le\sum_i N_i$ has finite third moment. The conditional $e_t$ thus has expectation tending to zero. For a fixed group $i$ the coefficient of $\log(t/a_i)$ has expectation
$$
 \mathbb E\Big[N_i a_i\big(\sum_j a_j N_j-a_i\big)\Big]
 = a_i\big[m^2 W+(v-m)a_i\big].
$$
Substitution proves the expansion.

## What happens when the Poisson intensity is random

[Chen, Hu, Shneer and Zou, Remark 5](https://doi.org/10.1017/jpr.2026.10138) invokes preservation of stochastic order under mixing. There are two different joint laws here.

* With a **shared intensity** $\Lambda$, condition on it and use their Theorem 3 on iid compound Poisson variables of that rate. Integrating both sides preserves the comparison. The unconditional variables generally depend on each other.
* With **independent copies of the mixed law**, each count has its own independent intensity. Conditioning can give different rates, so the same argument does not apply. Indeed, for $N\mid\Lambda\sim\operatorname{Pois}(\Lambda)$ one has $v-m=\operatorname{Var}\Lambda$. Any nonconstant nonnegative intensity of finite third moment therefore gives the reversed comparison for the Pareto jumps above. The count has finite third moment by $\mathbb E[N^3\mid\Lambda]=\Lambda^3+3\Lambda^2+\Lambda$.

To meet the essential-infimum-zero hypothesis of their Definition 2, take instead the **Lomax** jump $Z-1$, whose upper tail on $[0,\infty)$ is $1/(1+x)$. Its inverted tail $x/(1+x)$ is concave, and the law is continuous. The expansion remains valid after adding $-\mathbb E s^2$ to the constant in the numerator of the $t^{-2}$ term, where $s=\sum a_i N_i$. In particular the coefficient of $\log t/t^2$ is unchanged.

Here are details for the shift. Scale again to $c_i\le1$ and, conditional on the counts, use the fixed-jump formula at $t+s$. After multiplication by $t^2$ the leading term changes by $-ts^2/(t+s)$, which is dominated by $s^2$ and tends to $-s^2$. The change in the ordered-pair sum is bounded in absolute value by
$$
 \frac{2s}{t}\sum_{i\ne j}c_i c_j\log(t/c_j)
 + \frac{s}{t}\sum_{i\ne j}c_i c_j.
$$
This tends to zero for each fixed list and is bounded by a constant times $k^3$, since $s\le k$ and $c_j\log(1/c_j)\le 1/e$. The remaining error is bounded by $Ck^3$ as before. Dominated convergence proves the assertion. Thus the iid interpretation of the mixed-Poisson statement fails even for jumps satisfying that paper's support condition.
