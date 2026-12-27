# Three conjectures on paired order statistics

**Results.** Conjecture 1 holds, including atoms. Conjecture 2 fails, and for each $n\ge2$ only the two matching extremes universally preserve TP₂ densities. At $n=1$ the two extremes coincide. Conjecture 3 fails strictly for one fixed pair of polynomial copulas whose densities are strictly TP₂ on the unit square, simultaneously at every sample size $n\ge2$. [Two short counterexamples](short/README.md) give the negative answers at sample size two. [Sources and related work](SOURCES.md) discuss the scope of the results.

## Statements

J. S. Huang, Xiaoling Dou, Satoshi Kuriki and G. D. Lin, [Dependence structure of bivariate order statistics with applications to Bayramoglu’s distributions](https://doi.org/10.1016/j.jmva.2012.07.009), *Journal of Multivariate Analysis* **114** (2013), 201–208. See pp. 201–202 for the setup, (14) on p. 204 for the matched distribution, and [§4 on p. 206](https://www.sciencedirect.com/science/article/pii/S0047259X12001777/pdf#page=6) for all three numbered conjectures.

For $n$ independent copies $(X_i,Y_i)$ of a pair with joint CDF $H$ and marginal CDFs $F,G$, sort each coordinate separately in increasing order. Write $K_{r,s}^{(n)}(H)$ for the joint CDF of $(X_{r,n},Y_{s,n})$ and $K_+^{(n)}(H)=n^{-1}\sum_{r=1}^n K_{r,r}^{(n)}(H)$. This last distribution chooses the same independent uniform rank for both lists and has the original marginals. A nonnegative function $f$ is TP₂ if
$$
 f(x_1,y_1)f(x_2,y_2)\ge f(x_1,y_2)f(x_2,y_1)
 \qquad(x_1\le x_2,\ y_1\le y_2).
$$

1. For every TP₂ joint CDF $H$, every $n\ge1$, and all $1\le r,s\le n$, is $K_{r,s}^{(n)}(H)$ TP₂?
2. For every $H$ admitting a TP₂ density, every $n\ge1$, and all $1\le r,s\le n$, does $K_{r,s}^{(n)}(H)$ have a TP₂ density?
3. For each fixed $n\ge2$, each pair of fixed marginals $F,G$, and all couplings $H_1,H_2$ of those marginals, does $\rho(H_1)\le\rho(H_2)$ imply $\rho(K_+^{(n)}(H_1))\le\rho(K_+^{(n)}(H_2))$? Here $\rho$ is Pearson correlation, so both marginal variances must be positive and finite.

## 1. The CDF is TP₂

Fix $x_1<x_2,\ y_1<y_2$. For the larger thresholds put
$$
 U_\ell=1_{\{X_\ell\le x_2\}},\quad V_\ell=1_{\{Y_\ell\le y_2\}},\qquad
 (I,J,L)=\sum_{\ell=1}^n(U_\ell,V_\ell,U_\ell V_\ell).
$$
Write $D=\{I\ge r,J\ge s\}$, $A=\{X_{r,n}\le x_1\}$, $B=\{Y_{s,n}\le y_1\}$. The desired determinant is
$\Pr(D)^2\operatorname{Cov}(1_A,1_B\mid D)$ when $\Pr(D)>0$, and vanishes otherwise.

**A count fact.** For iid binary pairs with nonnegative covariance, conditional on $D$, the triple $(I,J,L)$ is associated. This means that any two increasing functions of the triple have nonnegative covariance.

Here is a proof. Initially suppose all four cell probabilities $p_{uv}$ are positive. Given $I=i$, the variable $J$ is a sum of $i$ independent indicators with success probability $p=\Pr(V=1\mid U=1)$ and $n-i$ with $q=\Pr(V=1\mid U=0)$, where $p\ge q$. As $i$ rises by one, the mass function increases in likelihood-ratio order. Indeed, with $w_j$ the mass of the common $n-1$ summands, the ratio is
$$
 \frac{(1-p)w_j+p w_{j-1}}{(1-q)w_j+q w_{j-1}},
$$
increasing in $j$ by log-concavity of $w$. To see the log-concavity directly, convolution of a log-concave sequence $z$ without internal zeros with a two-entry nonnegative sequence $(a,b)$ preserves this property. In the adjacent minor the cross term is $ab(z_j z_{j-1}-z_{j-2}z_{j+1})\ge0$, and the square terms are the adjacent minors of $z$ times $a^2,b^2$.

Restricting to $j\ge s$ preserves likelihood-ratio order, hence stochastic order. Thus under $D$, $J$ is stochastically increasing in $I$. Moreover,
$$
 \Pr(L=k\mid I=i,J=j)\ \propto\
 {i\choose k}{n-i\choose j-k}
 \left(\frac{p_{11}p_{00}}{p_{10}p_{01}}\right)^k .
$$
This is Fisher's noncentral hypergeometric law. Its likelihood ratio for $i+1$ versus $i$ is proportional on the overlap to
$(n-i-j+k)/(i+1-k)$, increasing in $k$, and both support endpoints move weakly right. Symmetry handles $j$. Consequently one can generate $I\mid D$, then $J\mid I,D$, then $L\mid I,J$ by successive quantiles of three independent uniforms, each resulting coordinate increasing in all uniforms. This proves association by the elementary product inequality for increasing functions (condition on one coordinate at a time and use the one-variable covariance inequality). Zero cells follow by continuity of the conditional moments when $\Pr(D)>0$. For example, independently flip each bit with probability $\epsilon\in(0,1/2)$, multiplying its pair covariance by $(1-2\epsilon)^2$, and let $\epsilon\downarrow0$.

**Apply the count fact.** TP₂ of $H$ with the upper arguments tending to infinity gives $H(x_2,y_2)\ge F(x_2)G(y_2)$, so the count fact applies. Conditional on all the labels $(U_\ell,V_\ell)$, the smaller-threshold indicators are independent across observations. Within a label $11$, their covariance is nonnegative by the TP₂ inequality at $x_1,x_2,y_1,y_2$, divided by $H(x_2,y_2)^2$. In each other cell at least one is constant. Hence $1_A,1_B$ have nonnegative covariance given the labels. For instance, each conditional binary pair can itself be generated by increasing functions of two independent uniforms.

The probability of $A$ given the labels depends only on $I,L$. It is the probability of at least $r$ successes with $L$ independent trials of probability $\alpha=\Pr(X\le x_1\mid U=V=1)$ and $I-L$ of probability $\beta=\Pr(X\le x_1\mid U=1,V=0)$. We have $\alpha\ge\beta$, since
$$
 H(x_1,y_2)F(x_2)\ \ge\ F(x_1)H(x_2,y_2)
$$
by TP₂ with the larger $y$ sent to infinity. If a cell is absent, set its unused parameter equal to the other one. Thus the probability increases in $I,L$, by adding a trial or upgrading a trial. The corresponding conditional probability of $B$ increases in $J,L$. The count fact and total covariance under $D$ now give the desired inequality. This proof allows ties and requires no differentiability. $\square$

## 2. Density classification

**Theorem.** For each $n\ge2$, among all $1\le r,s\le n$, exactly $(1,1)$ and $(n,n)$ preserve TP₂ densities for every absolutely continuous input with a TP₂ density. At $n=1$ the claim is immediate.

### A counterexample at the smallest sample size

On $[0,4)^2$, use the density $h/26$ with $h$ constant on unit squares. In order of increasing $x$ down the rows and increasing $y$ across the columns, set
$$
 h=\begin{pmatrix}
 1&1&1&1\\
 1&1&2&2\\
 1&1&2&4\\
 1&1&2&4
 \end{pmatrix}.
$$
Set it to zero off the square. Its logarithm on the square is $\log(2)$ times
$1_{\{x\ge1,y\ge2\}}+1_{\{x\ge2,y\ge3\}}$, a supermodular function. Hence the input density is TP₂.

For $n=2,(r,s)=(2,1)$, let $T(x,y)=\int_0^x\int_y^4 h(u,v)\,dv\,du$. The unnormalized probability of $\max X_\ell\le x,\min Y_\ell>y$ is $T^2$. Its negative mixed derivative is $2(Th-T_xT_y)$. Taking the four one-sided limits about $(2,2)$, rows and columns ordered from below to above, gives the output density matrix
$$
 \frac1{26^2}\begin{pmatrix}28&48\\36&60\end{pmatrix},
 \qquad \det=-48/26^4<0.
$$
The strict sign persists on open sets of rectangles with corners off the jumps. Changing the density on a null set cannot repair it.

### The same density works for every $r\ge2,\ s\le n-1$

Put $N=n-1,\ i=r-1,\ j=s-1$. At $(2,2)$ write
$$
 P_m(k,l)=[z^k w^l] (12+6z+4w+4zw)^m,\quad
 P=P_N(i,j),\qquad Q_{ba}=P_{N-1}(i-a,j-b)\quad(b,a=0,1).
$$
Negative or out-of-range indices give zero. The four coefficients count the unnormalized masses of the four quadrants, with $z$ marking $X\le2$ and $w$ marking $Y\le2$.

Let $M$ be the four one-sided limits of the output density, multiplied by $26^n/n$. Then
$$
 M=P\begin{pmatrix}1&2\\1&2\end{pmatrix}
 +N\begin{pmatrix}4&2\\6&2\end{pmatrix}
 Q\begin{pmatrix}2&4\\2&3\end{pmatrix}.
$$
Indeed the two selected order statistics may be supplied by the same observation, leaving $N$ others with lower counts $i,j$. Otherwise there are $nN$ choices of the two suppliers. The supplier of the selected $X$ has its $Y$ above or below threshold (index $b=0,1$), giving the row integrals $(4,2)$ or $(6,2)$ according to the side of the $x$ jump. The supplier of the selected $Y$ contributes the column integrals $(2,2)^t$ or $(4,3)^t$ with $a$ marking its lower $X$. This leaves the counts in $Q$. The argument applies away from jumps and then takes one-sided limits.

Expansion gives
$$
 \det M=2N\{4N\det Q-PQ_{01}\}.
$$
Under the normalized law of $N$ observations conditioned on lower counts $i,j$, denote the cell counts for $00,10,01,11$ by $D,A,B,L$, respectively. Removing a marked observation gives
$$
 (\mathbb ED,\mathbb EA,\mathbb EB,\mathbb EL)
 =\frac{N}{P}(12Q_{00},6Q_{01},4Q_{10},4Q_{11}).
$$
Removing two marked observations gives $\mathbb E(DL)=2\mathbb E(AB)$, since $12\cdot4=2\cdot6\cdot4$ and the remaining counts agree. Also $L=i-A,\ B=j-i+A,\ D=N-j-A$. Hence
$$
 \mathbb ED\,\mathbb EL-2\mathbb EA\,\mathbb EB=\operatorname{Var}A,
 \qquad
 \frac{4N\det Q}{PQ_{01}}=\frac{\operatorname{Var}A}{2\mathbb EA}.
$$
Here $Q_{01}>0$ because $1\le i\le N,\ 0\le j<N$. To bound the variance let $\pi_k=\Pr(A=k)$. The mass function of the size-biased $A$ shifted down by one, relative to $\pi_k$, is
$$
 \frac{(k+1)\pi_{k+1}}{\mathbb EA\,\pi_k}
 =\frac{(i-k)(N-j-k)}{2\mathbb EA\,(j-i+k+1)} .
$$
This follows from the multinomial formula. The ratio decreases on the support, and any extra shifted mass lies below it. Thus the shifted variable is stochastically smaller and $\mathbb E[A(A-1)]\le(\mathbb EA)^2$. The displayed determinant ratio is at most $1/2$. This proves strict negativity. Transposing the input treats $r\le n-1,\ s\ge2$. These two fixed densities, the displayed input and its transpose, together cover all rank pairs except the two matching extremes at every $n\ge2$.

### Why the matching extremes survive

For a positive smooth TP₂ density $f$ with CDF $H$, the density of the matching maxima is
$$
 nH^{n-2}\{Hf+(n-1)H_xH_y\}.
$$
We first work with smooth densities obtained by Gaussian convolution, so differentiation under integrals is justified. Integration in either variable up to a threshold preserves TP₂ by the two-by-two composition formula. Thus $H,H_x,H_y$ are TP₂. Write
$$
 a=\partial_x\log(f/H_x),\quad b=\partial_y\log(f/H_y),\quad
 c=\partial_x\log(H_y/H),\quad d=\partial_y\log(H_x/H).
$$
All are nonnegative. For $a$ use that $\partial_x\log f(x,y)$ is increasing in $y$ and compare with its weighted average below $y$, and similarly for $b$. For $c,d$ use $Hf\ge H_xH_y$, the differential TP₂ inequality for $H$. Also $c\le f/H_y,\ d\le f/H_x$.

Set $R=Hf,\ S=(n-1)H_xH_y,\ t=R/(R+S)$. Then
$$
 (\log(R+S))_{xy}=t(\log R)_{xy}+(1-t)(\log S)_{xy}
       +t(1-t)(a-c)(b-d).
$$
Here $(\log R)_{xy}\ge0$, and
$(\log S)_{xy}=af/H_x+bf/H_y\ge ad+bc$.
Since $(a-c)(b-d)\ge-ad-bc$, the result is nonnegative. This proves TP₂, including the prefactor. Negating both coordinates gives the matching minima.

For precision on regularity, convolution with independent centered Gaussians preserves TP₂ by composition in each coordinate. The identity behind composition of kernels $A,B$ is
$$
 \det[(AB)(x_i,y_j)]_{i,j=1}^2
 =\int_{u<v}\det[A(x_i,u),A(x_i,v)]_{i=1}^2
 \det\begin{pmatrix}B(u,y_1)&B(u,y_2)\\ B(v,y_1)&B(v,y_2)\end{pmatrix}\,du\,dv ,
$$
by expansion. The one-dimensional Gaussian translation kernel is strictly TP₂ and the threshold kernel $1_{\{u\le x\}}$ is TP₂. As the smoothing variance tends to zero, the sorted output converges in law by continuity of sorting. Its limiting law is absolutely continuous. Indeed, for a planar Lebesgue null set $N$,
$$
 \Pr\big((X_{r,n},Y_{s,n})\in N\big)
 \le\sum_{i,j=1}^n\Pr\big((X_i,Y_j)\in N\big)=0.
$$
For $i=j$ the pair has the given density. For $i\ne j$ it has the product of the two marginal densities. Every pair of ordered disjoint intervals on each axis therefore gives a nonnegative two-by-two probability determinant in the limit. This is the measure form of TP₂. The conditional-section construction below gives a finite TP₂ version.

Fix any excluded triple $(n,r,s)$. Its counterexample can also be smoothed. The two Gaussian compositions make the input strictly TP₂ because the original matrix has strictly positive minors on sets of positive measure. A negative output determinant for four sufficiently small ordered interval products persists by weak convergence. Thus this failure persists with a smooth, everywhere positive strictly TP₂ input density. The smoothing variance may depend on the triple.

### Lemma on density versions

An absolutely continuous bivariate probability law whose ordered interval rectangles have nonnegative two-by-two probability determinants admits an everywhere finite TP₂ density version.

**Proof.** Take a full-measure set of good vertical sections. Let $m(x)$ be the first marginal density. For good $x$ with $0<m(x)<\infty$, the conditional probabilities $P_x(I)$ of all rational intervals $I$ are the limits of ratios of probabilities on shrinking left and right $x$-intervals separately, simultaneously by differentiation. For any two such $x<x'$, the ratio ordering
$P_x(I)P_{x'}(J)\ge P_x(J)P_{x'}(I)$ holds for all ordered disjoint intervals $I<J$, first with rational and then arbitrary endpoints. Put
$$
 q(x,y)=\liminf_{k\to\infty} k\,P_x((y,y+1/k]).
$$
At distinct $y<y'$ use those interval inequalities with **independently chosen widths** $1/k,1/l$ at $y,y'$. For each fixed $l$ large, take the lower limit in $k$, then in $l$. This proves TP₂ wherever the limits are finite. To enforce finiteness everywhere, use the following common bound instead. Let $M$ be the unconditional second marginal probability measure. For any fixed good $x$, if both $M_x^-=\int_{t<x}m(t)\,dt$ and $M_x^+=\int_{t>x}m(t)\,dt$ are positive, the two corresponding normalized mixtures of $P_t$ are respectively smaller and larger in likelihood-ratio order than $P_x$. Choose two bounded rational intervals of positive $P_x$ mass on opposite sides of a median, separated by a gap. These exist by absolute continuity of each good section. Both mixtures give both anchors positive mass by the one-sided differentiation property at $x$. Comparing a short test interval against the right anchor with the lower mixture bounds $P_x(I)\le C_x M(I)$ for intervals lying below the right anchor. Comparing against the left anchor with the upper mixture gives the same bound above the left anchor. Hence all sufficiently short intervals obey this bound. Exclude the null set of $y$ where $kM((y,y+1/k])$ fails to converge to a finite value, and put all excluded rows and columns equal to zero (including rows with vanishing marginal tail on either side). Then $m(x)q(x,y)$ on the remaining rows and columns is a finite TP₂ version by differentiation. $\square$


## 3. Strict reversal for every sample size $n\ge2$

For $u\in[0,1]$ set $a(u)=u(1-u),\ t(u)=1-2u,\ b(u)=a(u)t(u)$. Write $f\otimes g$ for $f(u)g(v)$. Define
$$
 C_{\alpha,\beta}(u,v)=uv+\alpha(a\otimes a)+\beta(b\otimes b),\quad
 \theta=\tfrac14,\quad \epsilon=\tfrac1{100},\quad \delta=\tfrac1{20000},
 \qquad H_1=C_{\theta,\epsilon},\quad H_2=C_{\theta+\delta,0}.
$$

This is a two-term [Lancaster expansion](https://doi.org/10.1515/demo-2025-0028) in shifted Legendre polynomials. The normalized coefficients are $\alpha/3,\beta/5$. We use the same two copulas for every $n\ge2$. A single choice of common margins suffices to disprove Conjecture 3.

These are copulas throughout $\theta\le\alpha\le\theta+\delta,\ 0\le\beta\le\epsilon$. In fact, with $x=t(u),y=t(v),\ p(x)=(3x^2-1)/2$, the density is
$f=1+\alpha xy+\beta p(x)p(y)>0$ and the margins are uniform. Moreover
$$
 ff_{xy}-f_x f_y=\alpha+9\beta xy+
   \alpha\beta(xp'(x)-p(x))(yp'(y)-p(y))\ge\alpha-9\beta>0.
$$
Reversing both variables preserves TP₂. Thus the density is strictly TP₂ on the unit square. Its zero extension to the plane is TP₂, with equality on some rectangles. The input correlations equal $\alpha/3$ since $\int a=1/6,\ \int b=0$, using $\rho(C)=12\int_{[0,1]^2}(C-uv)\,du\,dv$ for uniform margins. Thus $\rho(H_1)-\rho(H_2)=-1/60000$.

**Effect of sorting.** Let $m=n-1\ge1$ and $I_m,J_m$ count observations at most $u,v$ in the corresponding coordinates. Write $W_m(C;u,v)=\Pr_C(I_m=J_m)$. By Huang et al., equation (30),
$$
 K_+^{(n)}(C)(u,v)=\mathbb E_C\min(I_n,J_n)/n,
$$
since precisely $\min(I_n,J_n)$ common ranks satisfy both thresholds. At fixed $u,v$ this is a polynomial in $C(u,v)$. Averaging the rank derivatives in their proof of Theorem 1 gives $W_m$ as its derivative. For a direct derivation, differentiate one observation’s contribution at a time. This adds the terms for cells $11,00$ and subtracts those for $10,01$. The mixed difference of the minimum is precisely the indicator of a tie among the remaining counts. The $n$ equal contributions cancel the factor $1/n$.

Let $T(\alpha,\beta)=\int_{[0,1]^2}K_+^{(n)}(C_{\alpha,\beta})(u,v)\,du\,dv$. We will show
$$
 T_\beta\ge \frac{n-1}{300n(n+1)},\qquad 0\le T_\alpha\le\frac1{8(n+1)}.
$$

For the first inequality, the joint count generating function is
$$
 \left[(1-u+uz)(1-v+vw)
       +(\alpha a(u)a(v)+\beta b(u)b(v))(z-1)(w-1)\right]^m .
$$
The sum of coefficients on its diagonal is $W_m$. On multinomial expansion each term before taking the diagonal has the form $c\,P(u,z)P(v,w)$ with $c\ge0$, since both corrections are of identical product form with nonnegative coefficients $\alpha,\beta$. Thus after taking the diagonal and integrating against $b(u)b(v)$, each term contributes $c\sum_j(\int b(u)[z^j]P(u,z)\,du)^2\ge0$. Keeping just the term with neither correction gives
$$
 T_\beta=\int (b\otimes b)W_m
 \ \ge\ \sum_{j=0}^m
 \left(\int_0^1 b(u){m\choose j}u^j(1-u)^{m-j}\,du\right)^2 .
$$
Let $U$ be uniform and $Z\mid U\sim\mathrm{Bin}(m,U)$, so $Z$ is uniform on $\{0,\ldots,m\}$ by beta integration. The sum is $n^{-1}\mathbb E[\mathbb E(b(U)\mid Z)^2]$. Since
$$
 \mathbb E[b(U)(Z/m-1/2)]=\int u b(u)\,du=-1/60,\qquad
 \mathbb E[(Z/m-1/2)^2]=\frac{m+2}{12m},
$$
conditional expectation and Cauchy–Schwarz bound the sum below by $12m/(60^2n(m+2))$, as claimed.

For the other inequality, integrate the tie probability first over both thresholds for each sample. The resulting area is $\sum_{j=0}^m D_j E_j$, where $D_j,E_j$ are the spacings between successive order statistics in the two lists with endpoints $0,1$ adjoined. Each marginal spacing has second moment $2/[n(n+1)]$, since the $n$ spacings of $m$ uniform observations are uniform on the simplex (equivalently, each tail probability is $(1-x)^m$). Using $2D_jE_j\le D_j^2+E_j^2$ gives $\int W_m\le2/(n+1)$. As $0\le a\le1/4$, the claimed upper bound for $T_\alpha=\int(a\otimes a)W_m$ follows.

Integrate $T_\beta$ from $0$ to $\epsilon$ at $\alpha=\theta$, and subtract the integral of $T_\alpha$ from $\theta$ to $\theta+\delta$ at $\beta=0$. For the same two inputs at every $n\ge2$,
$$
 \rho(K_+^{(n)}(H_1))-\rho(K_+^{(n)}(H_2))
 \ \ge\ 12\left(\frac{\epsilon(n-1)}{300n(n+1)}-\frac{\delta}{8(n+1)}\right)
 = \frac{13n-16}{40000n(n+1)}>0.
$$
This strict reversal is compatible with pointwise concordance monotonicity. At $u=v=1/2$ the first copula is smaller, whereas at $u=v=1/4$ it is larger. $\square$

**Size-two check.** For $n=2$ one has $K_+^{(2)}=uv+(1-u-v)C+C^2$ by Huang et al., equation (16), or directly from the maximum and minimum. Its integrated correlation difference is
$$
 12\left(\frac{\epsilon}{1800}+\frac{\epsilon^2}{210^2}
          -\frac{\delta}{72}-\frac{2\theta\delta+\delta^2}{900}\right)
 =\frac{28433317}{490000000000}.
$$
[verify.py](verify.py) independently integrates this polynomial using exact fractions and checks the jump determinants with integer arithmetic for $2\le n\le10,\ 2\le r\le n,\ 1\le s<n$ (285 cases). The general proofs do not use finite extrapolation.

**Why size two already suffices for the weak comparison.** For uniform margins the same size-two formula makes the output correlation strictly convex along any nonconstant segment of copulas. For example, let $C_\pm=uv\pm\eta(b\otimes b)$, with $0<\eta<1$. Since $|b'|\le1$, both have nonnegative densities. Both endpoints and their midpoint $uv$ have input correlation zero because $\int b=0$. The average of the endpoint output correlations exceeds the midpoint output correlation by
$$
 12\eta^2\left(\int_0^1 b(u)^2\,du\right)^2>0.
$$
Equal input correlations would force equal outputs by applying Conjecture 3 in both directions. This deduction from (16) already contradicts that conclusion. The construction above gives strict inequalities in opposite directions for one fixed pair at every $n\ge2$.
