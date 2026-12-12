# A convex program for capped public goods with mixed CES preferences

[Question and sources](README.md) · [Convexity and gap](../../lean/CesSpending.lean) · [Attainment](../../lean/CesRecovery.lean) · [Market theorem](../../lean/CappedCES.lean)

A unit price for each participant and project must do two jobs. It must split the cost of every funded project, and at those prices each participant must want the same allocation. We encode the first requirement by spending shares. To meet the second, we split a logarithmic marginal condition between the share and the amount funded. The split depends on the participant’s exponent. A single extra relative entropy per project makes these conditions compatible in one convex minimization.

## 1. Market and theorem

There are finitely many participants and projects. Each participant $i$ has a budget $B_i>0$, with $T=\sum_i B_i>0$. Each project $j$ has a cap $C_j\in(0,\infty]$. The coefficients $a_{ij}$ are nonnegative. The supported pairs are those with $a_{ij}>0$. Each participant and each project belongs to at least one supported pair.

Each participant chooses one of the following utility functions. In the formulas for a row, sums, products and minima use only its supported projects.

| Preference | Utility at funding $x$ |
|---|---|
| Real exponent $r_i\le1$, $r_i\ne0$ | $\left(\sum_j a_{ij}x_j^{r_i}\right)^{1/r_i}$ |
| Cobb–Douglas, $r_i=0$ | $\prod_j x_j^{a_{ij}}$ |
| Leontief | $\min_j x_j/a_{ij}$ |

For a negative exponent the utility is zero if a supported project receives zero. The Cobb–Douglas exponents need not sum to one. The linear case is $r_i=1$. All these types may occur simultaneously.

We use [Definition 1 of Kroer and Peters](https://arxiv.org/pdf/2503.16414v3#page=7) with these utilities. A Lindahl equilibrium consists of common funding $0\le x_j\le C_j$ with $\sum_j x_j\le T$ and nonnegative personalized unit prices $p_{ij}$ satisfying

* for every $i$, $p_i\cdot x\le B_i$ and $u_i(y)\le u_i(x)$ whenever $0\le y_j\le C_j$ for all $j$ and $p_i\cdot y\le B_i$,
* for every $j$, $\sum_i p_{ij}\le 1$, with equality if $x_j>0$.

In particular, individual demand compares against bundles that could cost more than $T$ to produce.

**Theorem.** The finite convex program below attains minimum zero. Every minimizer gives a Lindahl equilibrium by the displayed price rule. Unsupported prices are zero. The result allows unbounded projects, slack budgets and even aggregate cap capacity below $T$.

## 2. The program

Use a finite working cap $R_j=\min(C_j,2T)$, only for the spending variables. A tight working cap is genuine because the total spending is at most $T$. For each row choose $s_i$ and an initial score $g_{ij}$ on its supported pairs,

$$
\begin{array}{c|cc}
 & s_i & g_{ij}\\ \hline
\text{finite exponent }r_i & 1/(2-r_i) & s_i\log a_{ij}\\
\text{Leontief} & 0 & \log a_{ij}.
\end{array}
$$

Write $\ell_i=1-s_i$. Choose any row shifts $t_i$ such that

$$
c_{ij}=g_{ij}+t_i>\ell_i\log T
$$

on every supported pair. Zero shifts are fine when the inequalities already hold. An explicit choice is $t_i=1+\sum_j\max(0,\ell_i\log T-g_{ij})$, with initial score zero at missing pairs for this formula. A shift adds the same constant to all log scores of a row. It can affect which equilibrium the program selects.

All spending and quote variables $b_{ij},q_{ij}$ are nonnegative and fixed at zero on missing pairs. Put

$$
x_j=\sum_i b_{ij},\qquad o_j=\sum_i\ell_i b_{ij},\qquad
\tau_j=1-\sum_i s_iq_{ij}.
$$

Use nonnegative variables $\lambda_i,\mu_j$ and abbreviate $w_{ij}=\lambda_i+\mu_j$. Impose

$$
\sum_j b_{ij}\le B_i,\qquad x_j\le R_j,\qquad \tau_j\ge 0,
$$

$$
c_{ij}\le w_{ij}+s_i\log q_{ij}+\ell_i\log x_j
\quad\text{on every supported pair}.
$$

Omit logarithms with weight zero. A positive weight requires a positive argument. In particular a quote on a Leontief row may be fixed to zero or left unused. Write $L(u,v)=u\log(u/v)$, with $L(0,v)=0$ for $v\ge0$. Disallow $v=0$ if $u>0$. Minimize

$$
F=\sum_i B_i\lambda_i+\sum_j R_j\mu_j+
\sum_{ij}\bigl[s_i L(b_{ij},x_j)-c_{ij}b_{ij}\bigr]
+\sum_j L(o_j,\tau_j).
$$

Only supported pairs contribute to the double sum. The program is convex. Indeed, the log constraints bound constants above by concave functions. The relative entropy $L$ is the perspective of $u\mapsto u\log u$, extended by zero at the origin. The condition $o_j>0\Rightarrow\tau_j>0$ enforces its finite domain. The other relative entropies have $x_j\ge b_{ij}$. All remaining terms are affine. The equations use a constant number of variables and constraints per participant, project and supported pair. Logarithm hypographs and relative entropy epigraphs have standard exponential-cone representations.

The price rule on supported pairs is

$$
p_{ij}=\begin{cases} b_{ij}/x_j & x_j>0,\\ q_{ij} & x_j=0.\end{cases}
$$

## 3. An identity for the objective

Let $J(u,v)=L(u,v)-u+v$. The inequality $\log t\le t-1$ at $t=v/u$ gives $J(u,v)\ge0$ for positive arguments, with equality exactly when $u=v$. At $u=0$, $J(0,v)=v$, with the same equality condition.

Write $e_{ij}=w_{ij}+s_i\log q_{ij}+\ell_i\log x_j-c_{ij}$. Then

$$
\begin{aligned}
F={}&\sum_i\lambda_i\left(B_i-\sum_j b_{ij}\right)+
       \sum_j\mu_j(R_j-x_j)\\
 &+\sum_{ij} b_{ij} e_{ij}
   +\sum_{ij:s_i>0}s_i J(b_{ij},x_j q_{ij})
   +\sum_j J(o_j,x_j\tau_j).
\end{aligned}
$$

As before, the edge sums use supported pairs. For a positive column, expand the logarithms. The $\log q_{ij}$ terms cancel. The terms in $\ell_i b_{ij}\log x_j$ sum to $o_j\log x_j$ and cancel the corresponding remainder term. The linear terms from $J$ cancel since $\sum_i s_i b_{ij}+o_j=x_j$ and $\sum_i s_iq_{ij}+\tau_j=1$. At a zero column every supported row has $s_i=1$ by the log constraints, and all the terms involving spending on that column vanish.

This proves the lower bound zero. At equality we have complementary slackness for all budgets and caps, $e_{ij}=0$ for $b_{ij}>0$, and $b_{ij}=x_jq_{ij}$ wherever $s_i>0$. Thus a supported finite-power row pays a positive price even when the project is unfunded, and pays a positive amount whenever that project is funded. The price rule gives $p_{ij}x_j=b_{ij}$. Prices sum to one on funded projects. On an unfunded project all supporters are linear, so $\tau_j\ge0$ gives the required price bound. In the log constraints one may now replace $q$ by $p$ everywhere.

Conversely suppose feasible spending, nonnegative prices vanishing on missing pairs, and nonnegative multipliers have these payment and price properties, both complementary slackness conditions, and the log inequalities with their positivity requirements and equality on positive payments. Take $q=p$. Then $\tau_j\ge0$ and $o_j=x_j\tau_j$, including when $x_j=0$. The entire right-hand side vanishes. It remains to construct such a certificate and prove individual demand.

## 4. Attaining zero

Put $H(u)=u\log u-u$ for $u>0$, and $H(0)=0$. Let $K$ be the polytope of nonnegative spending on supported pairs with the stated budget and cap constraints. Write

$$
U_j(z,b)=\sum_i(s_i z_{ij}+\ell_i b_{ij}).
$$

For two spending matrices define the comparison

$$
\begin{aligned}
D(z,b)={}&\sum_{ij}\bigl[c_{ij}(z_{ij}-b_{ij})-
                 s_i(H(z_{ij})-H(b_{ij}))\bigr]\\
 &+\sum_j\bigl[H(U_j(z,b))-H(U_j(b,z))\bigr].
\end{aligned}
$$

It is continuous and antisymmetric. For fixed $b$ it is concave in $z$ on the whole nonnegative orthant of supported pairs. To see the one nontrivial part, let $o\ge0$ be fixed, write $v=(o,(s_i z_i)_i)$ and $S=\sum_k v_k$. Then

$$
H(S)-\sum_i s_i H(z_i)
=H(o)-\sum_k L(v_k,S)+\sum_{i:s_i>0}s_i z_i\log s_i.
$$

This is concave by the perspective argument, including at $S=0$. Take $o=o_j$ in each column. The term $-H(U_j(b,z))$ is also concave. Antisymmetry gives convexity in $b$.

Since $K$ is nonempty, compact and convex, Sion’s minimax theorem applies. The common minimax value is zero because $D(b,b)=0$ and swapping the arguments reverses the sign. Hence there is $b\in K$ with $D(z,b)\le0$ for every $z\in K$.

### Pricing the constraints

Write $Az\le h$ for the budget and cap inequalities, so $h>0$ componentwise. Set $f(z)=D(z,b)$. In the space of resource vectors and one additional real coordinate, the open convex set

$$
\{(u,v):\exists z\ge0,\ Az-h<u,\ f(b)-f(z)<v\}
$$

does not contain the origin. Here and below $z$ has only supported coordinates. Separate this set from zero with a nonzero functional positive on the set. Its coefficients are nonnegative since one can increase any coordinate. Its last coefficient is positive since $z=0$ puts $(0,v)$ in the set for sufficiently large positive $v$. Normalize that coefficient to one and write $(\lambda,\mu)$ for the others. Taking limits to the weak inequalities gives

$$
f(z)-f(b)\le(\lambda,\mu)\cdot(Az-h)\qquad(z\ge0).
$$

At $z=b$ every multiplier slack must vanish. With $w_{ij}=\lambda_i+\mu_j$ this becomes

$$
D(z,b)\le\sum_{ij} w_{ij}(z_{ij}-b_{ij})\qquad(z\ge0).
$$

We may now test changes to a single entry or a whole column, even when they would violate a budget or cap.

### Positive columns

Fix $x_j>0$. Put $u=b_{ij}$ and $s=s_i$. Changing $u$ to $u+v\ge0$ gives

$$
(c_{ij}-w_{ij})v-s[H(u+v)-H(u)]
+H(x_j+sv)-H(x_j+(1-s)v)\le0.
$$

If $u=0$ and $s>0$, division by $v>0$ and passage to zero give a contradiction from $-s(\log v-1)\to+\infty$. At $u>0$ differentiate at zero from both sides. At $u=0,s=0$ use the right derivative. Since $H'(x)=\log x$ for $x>0$, the result is

$$
c_{ij}-w_{ij}\le s\log(u/x_j)+(1-s)\log x_j
$$

with equality if $u>0$, omitting the first term at $s=0$. This gives the desired log conditions at the prices $u/x_j$.

### Zero columns

If $x_j=0$, a one-entry test with $v>0$ instead gives

$$
(c_{ij}-w_{ij})v-sH(v)+H(sv)-H((1-s)v)\le0.
$$

Divide by $v$. The only nonconstant term is $-(1-s)\log v$, which tends to $+\infty$ as $v$ decreases to zero if $s<1$. Thus all supporters have $s=1$.

Set $p_{ij}=\exp(c_{ij}-w_{ij})$ on the supported pairs in this column. This gives equality in the log inequalities. To bound their sum $P$, test the entire column $z_{ij}=p_{ij}$ simultaneously. The increment after subtracting the price of the constraints is

$$
\sum_i[p_{ij}\log p_{ij}-H(p_{ij})]+H(P)=P\log P.
$$

It must be nonpositive, so $P\le1$. These are the remaining prices needed in Section 3. We have proved attainment.

## 5. Why every minimizer gives individual demand

Fix any minimizer, using its prices from Section 3. One useful observation holds for all rows. If some supported project has $\mu_j=0$, then $\lambda_i>0$. Indeed $p_{ij}\le1$ and $x_j\le T$, so the log constraint gives

$$
\ell_i\log T<c_{ij}\le\lambda_i+\ell_i\log T.
$$

Thus the budget is tight by complementary slackness. If $\mu_j>0$ then $x_j=R_j=C_j$, so every comparison bundle has $y_j\le x_j$ there.

### Finite exponents

Write $r=r_i$, $s=s_i>0$. If $r<1$, all supported amounts are positive. For $r\le0$, a bundle missing any supported good gives zero utility and cannot improve. On the remaining domain, an increasing representative of the preference is

$$
\sum_j a_{ij}\phi_r(x_j),\qquad
\phi_r(u)=\begin{cases}u^r/r&r\ne0,\\ \log u&r=0.\end{cases}
$$

For negative $r$, dividing by $r$ reverses the order just as raising the positive sum to $1/r$ does. At $r=0$ use the logarithm of the product. Each summand is concave. Its weighted marginal is $g_j=a_{ij}x_j^{r-1}$, with $g_j=a_{ij}$ everywhere in the linear case.

Set $k=\exp((t_i-\lambda_i)/s)$. On a funded supported project the log equality gives

$$
p_{ij}=k\,g_j\exp(-\mu_j/s)
$$

since $(1-s)/s=1-r$. At a zero supported project the row is linear, $\mu_j=0$, and the log inequality gives $p_{ij}\ge k g_j$. Thus for any comparison bundle $y$,

$$
k g_j(y_j-x_j)\le p_{ij}(y_j-x_j)
$$

on every supported project. On a funded project with $\mu_j>0$ this uses $y_j\le x_j$. If all supported projects have positive cap multipliers, monotonicity alone suffices. Otherwise the budget is tight by the observation above. Summing and applying the tangent inequalities gives

$$
k\sum_j a_{ij}[\phi_r(y_j)-\phi_r(x_j)]\le p_i\cdot(y-x)\le0.
$$

This proves demand for every finite exponent.

### Fixed proportions

All supported amounts are positive. Choose a project attaining $\min_j x_j/a_{ij}$. If its cap multiplier is positive there can be no gain. Otherwise the budget binds, and the log inequality on this project shows that the minimum ratio is at least $\exp(t_i-\lambda_i)$. Every project with positive price is supported and has a positive payment. Equality in its log constraint gives

$$
x_j/a_{ij}=\exp(t_i-\lambda_i-\mu_j)\le\exp(t_i-\lambda_i).
$$

Consequently every such project attains the minimum. A strict improvement must increase every positively priced coordinate. The participant already pays the full positive budget, making that improvement unaffordable. This completes the proof.
