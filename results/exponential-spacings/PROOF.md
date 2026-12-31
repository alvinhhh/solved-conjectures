# Positive dependence of exponential spacings by insertion

Let $X_1,\ldots,X_n$ be independent exponentials of rates $w_i>0$. Put $X_{(0)}=0$ and $D_j=X_{(j)}-X_{(j-1)}$ for $1\le j\le n$.

**Theorem.** The spacings $D=(D_1,\ldots,D_n)$ can be realized as coordinatewise nondecreasing functions of independent random variables. In particular, for increasing Borel functions $f,g$ with $f(D),g(D)$ square-integrable,
$$
 \operatorname{Cov}(f(D),g(D))\ge 0.
$$
Here and below, increasing allows equality.

The following rule gives all equality cases. Call a coordinate *essential* to a test if the test is not almost surely a function of the other coordinates. If the rates are all equal, make each coordinate a separate block. Otherwise make two blocks, $\{1\}$ and $\{2,\ldots,n\}$. **Covariance is strictly positive exactly when some block contains an essential coordinate of each test.** The two coordinates in this rule may be different.

For $f(D)=D_i$ and $g(D)=D_j$ this answers the [conjecture of Khaledi and Kochar, p. 466](https://web.pdx.edu/~kochar/Papers/d_papers/PEIS2000.pdf#page=6). Two different gaps have positive covariance precisely when neither is the first and at least two rates differ. The same criterion applies to indicators of exceeding positive, finite thresholds.

## The order and the waiting times

For a permutation $\sigma$ of the labels, write
$$
 r_k=\sum_{h>k}w_{\sigma_h}\qquad(0\le k\le n).
$$
On the event of order $\sigma$, substitute $X_{\sigma_i}=d_1+\cdots+d_i$ in the joint density. The Jacobian is one, so the density on the positive orthant factors as
$$
 \prod_{i=1}^n w_{\sigma_i}e^{-r_{i-1}d_i}
 =
 \left(\prod_{i=1}^n \frac{w_{\sigma_i}}{r_{i-1}}\right)
 \prod_{i=1}^n r_{i-1}e^{-r_{i-1}d_i}.
 \tag{1}
$$
The parenthesis is the order probability. It describes successive draws without replacement, each proportional to the remaining weights. Thus after generating the order we can take
$$
 D_i=E_i/r_{i-1},
 \tag{2}
$$
where the $E_i$ are independent unit exponentials drawn independently of the entire order construction, including all its insertion uniforms. In particular $D_1$ is independent of the later vector. If all weights agree, every $r_k$ is deterministic.

## Add the largest weight

Generate the order by inserting labels in nondecreasing order of weight, breaking ties in any fixed way. Suppose the old list has length $m$ and residuals $r_0,\ldots,r_m$. Insert a label of weight $a$ at position $J$. For the conditional law of $J$ use the insertion formula in [Gnedin, §2.3, (7)](https://arxiv.org/html/2309.15799v1), in survival form
$$
 T_k(r)=\Pr(J>k\mid \text{old list})=
 \prod_{\ell=0}^{k-1}\frac{r_\ell}{a+r_\ell}
 \qquad(0\le k\le m+1).
 \tag{3}
$$
Indeed, divide the order probability in (1) after insertion at $j$ by the old one. The first $j-1$ denominators change, the inserted label contributes $a/(a+r_{j-1})$, and the remaining factors cancel. The ratio is $T_{j-1}-T_j$. These ratios sum to one since $T_0=1$ and $r_m=0$. This proves that the insertion has the required law, including when weights tie.

Use one fresh uniform $U$ on $(0,1)$ and take $J>k$ exactly when $U<T_k(r)$. The new residuals start at $a+r_0$, end at zero and satisfy
$$
 r'_k=
 \begin{cases}
  a+r_k &\text{if } U<T_k(r),\\
  r_{k-1} &\text{otherwise}
 \end{cases}
 \qquad(1\le k\le m).
 \tag{4}
$$
Each threshold is increasing in the old residuals. Crucially,
$$
 a+r_k\ \ge\ r_{k-1}
$$
because the $k$th old label has weight at most $a$. Increasing the old residuals can only switch the second branch to the first, an upward switch. Both branches are themselves increasing in the old residuals. Increasing $U$ can only switch them the other way.

Starting at a one-label list, it follows that all residuals are nonincreasing in all the insertion uniforms. This gives a monotone realization of the residual path itself by using the reflected uniforms $1-U$. By (2) all gaps are nondecreasing in the unreflected uniforms and the $E_i$.

## Strictness

We first work with bounded tests. Two increasing functions of independent inputs have nonnegative covariance. For one input $Z$, twice the covariance equals
$$
 \mathbb E[(h(Z)-h(Z'))(k(Z)-k(Z'))]
$$
for an independent copy $Z'$. This is strictly positive when neither function is almost surely constant. Indeed, take for each a lower and an upper interval of positive probability on which its values are separated. The intersections of the two lower and the two upper intervals still have positive probability. For several inputs condition on one of them. The conditional covariance is nonnegative by induction and the conditional means are increasing, so the same identity applies to them. In particular **one common input with two nonconstant conditional means suffices for strict positivity**.

By (1) the law of $D$ and every product of exponentials with positive rates have the same null sets on the positive orthant. Therefore a coordinate is essential precisely when its one-variable sections are nonconstant up to null sets on a positive-measure set of the other coordinates. One can also ignore all inessential coordinates simultaneously. Under a product exponential law, replace them one at a time by independent copies. Each replacement leaves the value unchanged almost surely. Conditional on the retained coordinates the two resulting evaluations are independent copies with identical values, hence constant conditionally.

If $i$ is essential, increasing the scale of the $i$th coordinate of a product exponential law strictly increases the mean of the test. On every nonconstant increasing section there is a positive-length interval of levels for which the upper level set is a ray with a finite, strictly positive endpoint. Increasing the scale strictly increases the probability of each such ray. Integrate first over levels and then over the other coordinates. This proves the assertion, also if other scales are increased at the same time. For a fixed order write $m(t)$ for the mean of the test with $E_i$ set to $t$, averaging the other exponentials. It is increasing. If $i$ is essential, the scale comparison gives $\mathbb E m(2E_i)>\mathbb E m(E_i)$. Since $2E_i$ and $E_i$ have equivalent laws, $m(E_i)$ cannot be almost surely constant. Since there are finitely many orders of positive probability, their mixture is nonconstant as well. Thus a shared essential coordinate suffices. This handles singleton blocks.

Suppose now that the smallest weight $b$ occurs $s<n$ times. Consider just the uniform $U_*$ that inserts the first strictly larger weight $a$ into these $s$ labels. On a positive-length interval near zero it puts $a$ last. On a positive-length interval near one it puts $a$ first. Changing from the former to the latter decreases **every** residual after $1,\ldots,s$ draws by $a-b>0$.

Fix any $k\in\{1,\ldots,n-1\}$. Choose an integer $l$ with $0\le l\le n-s-1$ and $1\le k-l\le s$, for example $l=\max(0,k-s)$. Force $l$ later insertions to go first and all other later insertions to go last. Each prescription can be enforced for all possible old lists by a common interval of its own uniform. There are only finitely many lists and both end positions have positive conditional probability for each. These restrictions together have positive probability. The final order then consists of $l$ new labels, the original $s+1$ labels, and a fixed suffix. The residual after $k$ draws strictly decreases as $U_*$ moves between the two intervals, and nowhere can any residual increase.

Consequently, for **every** test with some essential $i\ge2$, its conditional mean given $U_*$ is nonconstant. Take $k=i-1$ above and integrate over the $E_j$ first. On the indicated event the scale of gap $i$ strictly increases and all others weakly increase. Off the event the mean cannot decrease. The events used for the two tests need not coincide. They give variation of both conditional means in the same input $U_*$. This proves strict positivity for the second block. Conversely, tests using disjoint blocks are independent by (1)–(2) and the simultaneous removal of inessential coordinates.

Finally clip each test to $[-B,B]$. The clippings converge in $L^2$, proving the weak inequality in general. Any specified essential coordinate remains essential for all sufficiently large $B$, since the subspace of functions of the other coordinates is closed in $L^2$. Each test minus its clipping is increasing. Expanding the original covariance therefore bounds it below by the covariance of the clippings, which proves strictness as well. The independence argument for disjoint blocks is unchanged. The gaps themselves have finite second moments by (2).
