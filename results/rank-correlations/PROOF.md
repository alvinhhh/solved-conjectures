# Adjacent order-statistic correlations can have arbitrarily many peaks

[Counterexamples in Lean](FORMAL.md) · [Source statements](SOURCES.md)

For a single i.i.d. sample of size $n$ write
$$
 \rho_{i,t}=\operatorname{Corr}(X_{(i)},X_{(i+t)}),\qquad 1\le i\le n-t,
$$
where the ranks are in increasing order and the correlations are Pearson correlations. We disprove all three shape conjectures of [Hung, Chen and Balakrishnan](https://doi.org/10.3103/S1066530716030030). In fact, for every $M\ge1$ and $n=3M+1$, each of the following classes admits a law for which the lag-one correlations have **exactly $M$ strict interior maxima**, at $2,5,\ldots,3M-1$.

* Smooth positive strictly decreasing densities on a bounded interval.
* Smooth positive symmetric densities on a bounded interval, strictly increasing to the center and strictly decreasing thereafter.

Smoothness here is on the support interior. Both constructions use polynomial quantiles with positive derivative even at the endpoints. A final perturbation also gives unbounded-support examples. For power quantiles alone, a positive result survives with an explicit rule for finding the mode.

## The questions and small counterexamples

See the [source notes](SOURCES.md) for the precise versions. Conjecture 1 carries the exponential ordering over to strictly decreasing densities, with a reflected maximum and endpoint comparison for increasing densities. In the decreasing case it predicts a strict rise to $i=\lceil(n-t)/2\rceil$ followed by a strict fall when $1\le t\le n-3$, and $\rho_{1,t}>\rho_{2,t}$ for $1\le t=n-2$. Conjecture 2 asks for a central peak for symmetric densities, requiring equal central maxima and strict slopes on either side when the number of entries is even. Conjecture 3 asks for concavity for every continuous law. The last two concern $1\le t\le n-3$.

Write $V_j=U_{(j)}$ for uniform order statistics, $X_{(j)}=Q(V_j)$, $v=2u-1$. At lag one the following entries are **squared** correlations.

| $n$ | $Q(u)$ | $i=1$ | $i=2$ | $i=3$ | $i=4$ |
|---|---|---:|---:|---:|---:|
|3| $u^2$ | $37/117$ | $12/37$ | | |
|4| $u^{11}$ | $115/752$ | $16/65$ | $1/4$ | |
|5| $u^2$ | $17/45$ | $33/68$ | $27/55$ | $32/81$ |
|4| $v+21v^3$ | $165/533$ | $43681/152100$ | $165/533$ | |

The first three rows have peaks at $2,3,3$ instead of $1,2,2$. The law with quantile $u^a$ has density $x^{1/a-1}/a$ on $(0,1)$, strictly decreasing when $a>1$. Reflection $X\mapsto1-X$ reverses each profile, violating the increasing-density assertions. For examples with bounded positive endpoint densities, $u+u^2$ at $n=3$ and $u+250u^{12}$ at $n=4$ give the same strict comparisons as the corresponding first two rows.

The cubic is antisymmetric about $1/2$, with derivative $2+126v^2>0$. Thus its density is symmetric with a strict central mode. Its correlations have a strict middle minimum. This violates both concavity of the correlations themselves and unimodality. When $n=5$, $Q(u)=u^9-(1-u)^9$ gives a profile of the form $A>B=B<A$. Reflection forces the middle tie but leaves open whether it is a maximum. Here it is a minimum.

To justify the table, for $r\ge0$ the beta density gives
$$
 M_i(r)=\mathbb E V_i^r=\prod_{h=i}^n\frac{h}{h+r}.
$$
Given $V_j=y$, the $j-1$ observations below it are the ordered values of independent uniforms on $(0,y)$. Thus $V_i=yB$ in conditional law for $i<j$, where $B$ has beta parameters $i,j-i$ independent of $y$. For any strictly increasing polynomial $Q$, both $Q(y)$ and $\mathbb E Q(yB)$ are strictly increasing, so their covariance is positive by the independent-copy identity. All the comparisons of squares therefore compare the correlations in the same order. Conditional scaling also gives
$$
 \mathbb E[V_i^r V_j^s]=\frac{M_i(r)}{M_j(r)}M_j(r+s)\qquad(i\le j),
$$
including the immediate diagonal case. Expand the polynomials, subtract the products of means and divide the squared covariances by the two variances. [Exact calculations](verify.py) and [their values](results.json) include every example above.

## The mode for power quantiles

For $Q(u)=u^a,\ a>0$, each lag profile rises strictly to a maximum and then falls strictly, with a possible two-term tie at the top and with endpoint maxima allowed. For fixed $n$, all profiles of length at least two eventually rise strictly as $a\to\infty$.

Indeed set $g_i=M_i(2a)/M_i(a)^2-1>0$. The same moment formulas, valid for real powers, give
$$
 \rho_{i,t}^2=g_{i+t}/g_i,\qquad
 1+g_i=\prod_{h=i}^n\left(1+\frac{a^2}{h(h+2a)}\right).
$$
Write $r_i=g_{i+1}/g_i=1-a^2/H_i$, where $H_i=(i+a)^2g_i/(1+g_i)$. With $q=i+a$, cancellation yields
$$
 (1+g_{i+1})(H_{i+1}-H_i)=(2q+1)g_{i+1}-a^2=:B_i.
$$
Whenever $B_{i+1}\ge0$, the product formula gives
$$
 g_{i+1}\ge\frac{a^2}{2q+3}
 \left(1+\frac{2q+3+a^2}{(q+1)^2-a^2}\right)>
 \frac{a^2}{2q+1},
$$
since $(2q+1)(2q+3+a^2)>2((q+1)^2-a^2)$. Thus $B_i>0$. The signs of the differences of $r_i$ run from positive to negative with at most one zero in between.

The ratio of successive squared correlations is $r_{i+t}/r_i$. Until the comparison window reaches the peak it exceeds one. Once $r_{i+t}\le r_i$, either both indices are at or beyond the first maximizer or they straddle that maximizer. In the former case the next window, if present, is strictly on the falling side. In the latter the right endpoint is already past the first maximizer, and the left endpoint rises on the next step. In both cases the next comparison is strict in the same direction. This gives the mode rule of taking the first nonincrease, with a tied next entry at equality, or the last index if none occurs. Finally
$$
 g_i\sim\frac{(a/2)^{n+1-i}}{\prod_{h=i}^n h},\qquad
 \rho_{i,t}^2\sim (2/a)^t\prod_{h=i}^{i+t-1} h
$$
for fixed indices as $a\to\infty$. The leading constants increase strictly with $i$.

## Inserting a drop and rebuilding a rising tail

For lag one abbreviate $\rho_j=\rho_{j,1}$ and put $d_j=n+1-j$. Start with a fixed strictly increasing polynomial $P$, take $2\le i\le n-1$, and put $c=b^{d_i/2-1/4}$ as an integer exponent $b$ tends to infinity. Use either
$$
 P_b(u)=P(u)+c u^b,\qquad
 \text{or}\qquad P_b(u)=P(u)+cW_b(u),\quad W_b(u)=u^b-(1-u)^b .
$$
In the second case assume $i>n/2$ and $P(1-u)=-P(u)$. Then the new profile is symmetric under $j\mapsto n-j$. The step has three effects.

1. Entries $\rho_j$ through $i-1$ converge to their old values, starting at 1 in the first case and $\lceil n/2\rceil$ in the second.
2. The new entry $\rho_i$ tends to zero.
3. For $i<j<n$, the new $\rho_j\sim\sqrt{2j/b}$, so this tail rises strictly for sufficiently large $b$.

For the first assertion, $M_j(b)\asymp b^{-d_j}$ and $\mathbb E(1-V_j)^b\asymp b^{-j}$. On the indicated protected ranks up to and including rank $i$ the relevant exponents are at least $d_i$, giving $L^2$ perturbations of order at most $b^{-1/4}$.

At ranks $j\ge i+1$ the right power has standard deviation asymptotic to $c\sqrt{M_j(2b)}$, diverging at least as $b^{1/4}$. Its centered standardized version tends to zero in $L^1$, since the norm is at most $2M_j(b)/\sqrt{\operatorname{Var}(V_j^b)}$. The old bounded term and, when present, the scaled left power change the standardized version by $o(1)$ in $L^2$. Indeed the latter power has $L^2$ norm $O(b^{(d_i-j)/2-1/4})=O(b^{-3/4})$. For centered nonzero variables, changing $X$ to $Y$ changes the normalized vector by at most $2\|X-Y\|_2/\|X\|_2$. The correlation with the fixed bounded variable $P(V_i)$ therefore tends to zero. Replacing that variable by $P_b(V_i)$ costs $o(1)$ by the first estimate.

For the third assertion the scaled left powers alone change the standardized variables by $O(b^{-1})$. With those terms removed, the leading covariance is
$$
 c^2\mathbb E[V_j^bV_{j+1}^b]
 =c^2\frac{j}{j+b}M_{j+1}(2b)\asymp b^{d_i-d_j-1/2}.
$$
The product of the power means is smaller by $O(b^{-d_{j+1}})$ in relative terms. The old covariance stays bounded and each mixed covariance is $O(c b^{-d_{j+1}})$, lower order because $d_i\ge3$ whenever this tail is nonempty. Dividing by the standard deviations and using $M_j(2b)/M_{j+1}(2b)=j/(j+2b)$ proves assertion 3. Nothing requires an ordering between entries $i$ and $i+1$.

## Placing the peaks

**Decreasing density.** Start with $P(u)=u+Au^a$ for a large integer $a$ and then a large $A>0$. All entries rise strictly by the power result and continuity after division by $A$. Perform the one-sided step at $i=3,6,\ldots,3M=n-1$. Each time the previous rise through $i-1$ is preserved and the drop at $i$ creates a strict peak at $i-1$. If there is another step, its required rise starts at $i+1$ and is supplied by assertion 3. The final quantile has positive strictly increasing derivative, hence a strictly decreasing density since $f(P(u))=1/P'(u)$.

**Symmetric density, odd $M=2m+1$.** Here $n=2h,\ h=3m+2$. Start with $P(u)=u-1/2$, whose squared correlations $j(n-j)/[(j+1)(n+1-j)]$ peak strictly at $h$. Use the two-sided step at $i=h+1,h+4,\ldots,h+1+3m=n-1$. The center remains a peak by the first drop and symmetry. Each later step preserves the rise from $i-2$ to $i-1$ supplied by the previous tail and creates the next peak $i-1$ and its reflection.

**Symmetric density, even $M=2m$.** Here $n=2h+1,\ h=3m$. Start with $P=W_a$ for sufficiently large integer $a$. The right half rises strictly from $j=h+1$ onward. Indeed the variance at rank $j\ge h+1$ is asymptotic to $M_j(2a)$, except at the median $h+1$ where it is asymptotic to $2M_j(2a)$. The same-rank cross moment is bounded by $4^{-a}$, and the squared means are negligible. The dominant adjacent covariance term is $jM_{j+1}(2a)/(j+a)$, of order $a^{-d_j}$. The reflected same-side moment is $O(a^{-j-1})$. One mixed product $V_j^a(1-V_{j+1})^a$ is at most $4^{-a}$. The other has expectation $O(a^{-n})$, since enlarging the adjacent integration triangle $0<x<y<1$ to the square bounds its integral by a fixed multiple of
$$
 \int_0^1 x^{j-1}(1-x)^a\,dx
 \int_0^1 y^a(1-y)^{n-j-1}\,dy .
$$
The mean product is $O(a^{-d_j-d_{j+1}})$. Hence $\rho_{h+1}\sim\sqrt{(h+1)/a}$ and $\rho_j\sim\sqrt{2j/a}$ for $j\ge h+2$. The leading constants give the required rise. Now apply the two-sided step at $i=h+3,h+6,\ldots,h+3m=n-1$. The initial rise supplies the first peak and each subsequent rise comes from the preceding tail.

For either symmetric construction $W_b'$ is positive, strictly decreasing to the left of $1/2$ and strictly increasing to the right for $b>2$. The resulting density has the claimed shape. At each stage only finitely many strict comparisons must persist, so one may fix a sufficiently large integer $b$ before proceeding. All coefficients can be taken rational by choosing $b$ to be a fourth power and $A$ integral. In each construction every triple of entries $(3r+1,3r+2,3r+3)$, $0\le r<M$, has a strict peak at its middle. Every other entry is adjacent to one of those peaks, excluding any others.

For an explicit symmetric example with $n=10$, use $Q=W_1+400W_{64}$. The first five squared correlations lie strictly between $a/10^5$ and $(a+1)/10^5$ for $a=18531,20609,20222,18993,21283$, respectively. Reflection supplies the other four, giving peaks at $2,5,8$.

Finally one may add $-\varepsilon\log(1-u)$ to a one-sided quantile, or $\varepsilon\log(u/(1-u))$ to a symmetric quantile. These preserve the prescribed derivative shapes and make the supports a half-line and the whole line respectively. Each uniform rank density is bounded by $n$, and both endpoint logarithms are square-integrable on $(0,1)$. The perturbed rank variables converge in $L^2$ as $\varepsilon\downarrow0$, so all finitely many required strict comparisons survive for sufficiently small positive $\varepsilon$.
