# A first-order method for capped Lindahl equilibrium

[Question and sources](README.md) · [Market formalization](../../lean/CappedDynamics.lean) · [Box convergence](../../lean/Extragradient.lean) · [Numerical checks](verify.py)

## Theorem

There are $n\ge 1$ participants and $m$ divisible public projects. Participant $i$ has budget $B_i>0$ and utility $a_i\cdot x$, where $a_{ij}\ge 0$. Each project has at least one positive valuation and has a cap $C_j\in(0,\infty]$. Write $T=\sum_i B_i$. A missing cap means $C_j=\infty$.

There is an explicit first-order iteration whose reported allocation $X$ and personalized prices $p$ satisfy at every step

$$
0\le X\le C,\qquad \sum_j X_j\le T,\qquad
p_{ij}\ge 0,\qquad \sum_i p_{ij}=1,\qquad
a_{ij}=0\ \Longrightarrow\ p_{ij}=0,\qquad p_i\cdot X\le B_i .
$$

The entire sequence of pairs converges to some $(x^*,p^*)$ satisfying these conditions and

$$
a_i\cdot y\le a_i\cdot x^*
\quad\text{whenever}\quad
0\le y\le C,\quad p_i^*\cdot y\le B_i .
$$

This is a Lindahl equilibrium in [Kroer and Peters, Definition 1](https://arxiv.org/pdf/2503.16414v3#page=7). Column totals of one give zero profit on every production plan. The comparison bundle $y$ can have total funding greater than $T$.

## The update

Scale each row by a positive factor so that every positive entry exceeds one. For a concrete choice put

$$
r_i=2\left(1+\sum_{j:a_{ij}>0}\frac{1}{a_{ij}}\right),
\qquad v_{ij}=r_i a_{ij}.
$$

Every positive $v_{ij}$ is then at least two. This preserves all of each participant’s utility comparisons. Define the working box $Z$ by

$$
c_j=\min(C_j,2T),\quad U_i=1+\frac{\sum_j v_{ij}c_j}{B_i},\qquad
z=(\lambda,x)\in Z=[0,U]\times[0,c].
$$

Here $x$ denotes provisional funding. Form a total score, personalized prices and spending by

$$
S_j(\lambda)=\sum_i v_{ij}e^{-\lambda_i},\qquad
p_{ij}(\lambda)=\frac{v_{ij}e^{-\lambda_i}}{S_j(\lambda)},\qquad
s_i(z)=\sum_j p_{ij}(\lambda)x_j .
$$

Support makes $S_j$ strictly positive even when $x_j=0$. Set

$$
F(z)=\big((B_i-s_i(z))_i,(-\log S_j(\lambda))_j\big),\qquad
M=(n+m)\left(1+\sum_j(1+2c_j)\right)^2.
$$

Take $z_0=0$ and $\eta=1/(1+M)$. More generally, any $z_0\in Z$ and $\eta>0$ with $\eta^2 M<1$ work. Let $\Pi$ clip each coordinate to its interval in $Z$. From $z=z_k$ compute

$$
w=\Pi(z-\eta F(z)),\qquad z_{k+1}=\Pi(z-\eta F(w)).
$$

Both projections start from $z$. At each $z_k=(\lambda,x)$ report

$$
d(z_k)=\max\left(1,\max_i \frac{s_i(z_k)}{B_i}\right),\qquad
X_k=\frac{x}{d(z_k)},\qquad p_k=p(\lambda).
$$

The scaling only affects the report. It gives $p_i\cdot X_k=s_i(z_k)/d(z_k)\le B_i$. Summing over $i$ and using column totals gives $\sum_j X_{kj}\le T$. All the other claimed feasibility properties follow from the box and the price formula.

For example, with one participant, one uncapped project, $a=1$ and $B=1/1000$, the first update from zero gives $x=2B$ and a unit price. Indeed $v=4$ and $\eta\log 4>2B$. The predictor is $(0,2B)$, so the second evaluation uses spending $2B$ and the corrected state is $(\eta B,2B)$. The report is $B$, which is affordable.

### Why this is a first-order method

For the smooth function

$$
\Phi(\lambda,x)=B\cdot\lambda+\sum_j x_j\log S_j(\lambda)
$$

direct differentiation gives $F=(\nabla_\lambda\Phi,-\nabla_x\Phi)$. The function is convex in $\lambda$ for nonnegative $x$ and linear in $x$. The update is [Korpelevich’s extragradient method](https://cs.uwaterloo.ca/~y328yu/classics/extragrad.pdf). With the positive entries stored sparsely, a step and its report use $O(n+m+|\{(i,j):a_{ij}>0\}|)$ real operations, counting each exponential and logarithm as one operation.

The link with [Program (16)](https://arxiv.org/pdf/2503.16414v3#page=24) explains the price normalization. For a unit of funding on project $j$, let $b$ be a vector of contribution shares supported on the positive valuations and summing to one. With a zero-share term interpreted as zero,

$$
\sum_{i:b_i>0} b_i\left(\log\frac{v_{ij}}{b_i}-\lambda_i\right)
=\log S_j-\sum_{i:b_i>0}b_i\log\frac{b_i}{p_{ij}}
\le \log S_j .
$$

Equality holds at $b=p_{\cdot j}$. The inequality follows by applying $\log t\le t-1$ to $p_{ij}/b_i$ and summing. Thus maximizing out the shares after introducing spending multipliers leaves a log total for each unit of funding. The rest of the proof establishes the equilibrium conditions directly.

## Two bounds on the field

Use the Euclidean norm. Take $z=(\lambda,x)$ and $z'=(\mu,y)$ in $Z$, and write $\Delta=\lambda-\mu$. For one column write $p=p_{\cdot j}(\lambda)$, $q=p_{\cdot j}(\mu)$ and $h=\log S_j(\mu)-\log S_j(\lambda)$. On their common support,

$$
\log(p_i/q_i)=-\Delta_i+h.
$$

The two nonnegative relative entropies, by the preceding log inequality, give

$$
p\cdot\Delta\le h\le q\cdot\Delta.
$$

The contribution of that column to $\langle F(z)-F(z'),z-z'\rangle$ is

$$
x_j(h-p\cdot\Delta)+y_j(q\cdot\Delta-h)\ge 0 .
$$

Summing proves monotonicity. Also $|h|\le D=\|z-z'\|$, since both weighted averages lie between $-D$ and $D$. Thus on the common support $|\log p_i-\log q_i|\le 2D$. For numbers in $(0,1]$ the difference of their logarithms has absolute value at least their distance. This proves $|p_i-q_i|\le 2D$, also true where both vanish. It follows that

$$
|s_i(z)-s_i(z')|\le\sum_j(1+2c_j)D,\qquad
\|F(z)-F(z')\|^2\le M D^2 .
$$

In particular $M$ bounds the **squared** Lipschitz ratio.

## Existence on the box

Call $u\in Z$ a solution of the variational inequality if

$$
\langle F(u),q-u\rangle\ge 0\qquad(q\in Z).
$$

Coordinatewise clipping is nonexpansive and satisfies
$\langle a-\Pi a,q-\Pi a\rangle\le 0$ for $q\in Z$, as seen on each interval. In particular a fixed point of $u\mapsto\Pi(u-tF(u))$ for $t>0$ is a solution.

For $\epsilon>0$ choose $0<t<\epsilon/(\epsilon^2+M)$. Consider the continuous map

$$
P(z)=\Pi\big((1-t\epsilon)z-tF(z)\big).
$$

Expanding a squared difference, monotonicity makes the cross term nonpositive because $1-t\epsilon>0$. Thus

$$
\|P(z)-P(z')\|^2\le\big((1-t\epsilon)^2+t^2M\big)\|z-z'\|^2
$$

with factor strictly below one. A minimizer of $\|P(z)-z\|^2$ on the nonempty compact box must be fixed, since applying $P$ would otherwise reduce the minimum. This gives a solution for $F+\epsilon\,\mathrm{id}$. Take a convergent subsequence of these solutions for $\epsilon=1/(k+1)$. For every $q\in Z$, continuity passes its defining inequality to the same limit. This proves existence for $F$.

## Why the last iterates converge

Write $z^+=\Pi(z-\eta F(w))$. For any $u\in Z$, use the projection inequality for $z^+$ with test point $u$ and for $w$ with test point $z^+$. Expanding the squares gives

$$
\begin{aligned}
\|z^+-u\|^2 \le {}&\|z-u\|^2-\|z-w\|^2-\|z^+-w\|^2\\
&-2\eta\langle F(w),w-u\rangle
+2\eta\langle F(z)-F(w),z^+-w\rangle .
\end{aligned}
$$

The last term is at most $\eta^2M\|z-w\|^2+\|z^+-w\|^2$. For a solution $u$, monotonicity and its defining inequality give $\langle F(w),w-u\rangle\ge0$. Hence

$$
\|z^+-u\|^2\le\|z-u\|^2-(1-\eta^2M)\|z-w\|^2 .
$$

Distances to every solution are nonincreasing. Using one existing solution and summing, we obtain $\|z_k-w_k\|\to0$. A convergent subsequence exists by compactness, and continuity makes its limit a fixed point of the predictor, hence a solution. Using this limit as $u$, the distances decrease to zero along the entire sequence. This proves convergence to one point, without assuming the solution set is a singleton.

## From the box solution to the original market

Write $(\lambda,x)$ for the limit, with prices and spending as above. Testing one coordinate at a time in the variational inequality gives

$$
\begin{aligned}
\lambda_i>0&\ \Longrightarrow\ s_i\ge B_i, &
\lambda_i<U_i&\ \Longrightarrow\ s_i\le B_i,\\
x_j>0&\ \Longrightarrow\ S_j\ge1, &
x_j<c_j&\ \Longrightarrow\ S_j\le1 .
\end{aligned}
$$

On funded projects $p_{ij}\le v_{ij}e^{-\lambda_i}$, so $e^{\lambda_i}s_i\le\sum_jv_{ij}c_j$. If $\lambda_i=U_i$, then $s_i\ge B_i$ and $e^{U_i}\ge1+U_i>\sum_jv_{ij}c_j/B_i$, a contradiction. Thus every budget is respected and a positive multiplier forces equality.

Column totals now give $\sum_j x_j=\sum_i s_i\le T$. Since $T<2T$, any binding working cap is an original cap. In particular an alternative $0\le y\le C$ with $y_j>x_j$ must have $x_j<c_j$, **even if $y_j$ itself exceeds $2T$**.

Fix a participant and any such $y$ with $p_i\cdot y\le B_i$. For an increase in coordinate $j$ we have $S_j\le1$ and therefore $v_{ij}e^{-\lambda_i}\le p_{ij}$. For a decrease the inequality reverses because $x_j>0$. Multiplying by the signed changes and summing gives

$$
e^{-\lambda_i}v_i\cdot(y-x)\le p_i\cdot(y-x).
$$

If $\lambda_i>0$ the right side is nonpositive by budget equality. If $\lambda_i=0$, every liked project satisfies $S_j\ge v_{ij}>1$, so none can increase. This also handles a row of zeros. In both cases $v_i\cdot y\le v_i\cdot x$, and division by the positive row factor gives the desired comparison for $a_i$.

Finally, both prices and the report divisor are continuous on the box, and the divisor equals one at this solution. The reported allocations and prices therefore converge to the equilibrium just proved. $\square$
