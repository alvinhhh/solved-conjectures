# Small triple intersections, every horizon from 13 in a single argument

**Theorem.** Scale the law of omitted four-sets to total mass $U=7/4$, and let $p_i,q_{ij},w_{ijk}$ be the masses omitting the indicated points. Let $P$ be a pair of maximum joint omission mass $a$ and $Q$ a pair of maximum mass $b$ on the other five points. Write $J$ for the remaining three points. If
$$
 \max w_{ijk}\le .80,\qquad a+b\le1.90,
$$
then the balanced partition with anchor probability $3/7$ dominates strictly for every $n\ge13$. This proof uses [power.py](power.py), function `weak`, for all horizons together. No other horizon theorem, stationarity, or support restriction is used.

Let $F$ denote the product mass of failure (a common omission) over $n$ draws. Balanced failure mass is $5-3(3/4)^n-4(1/4)^n$, by counting words without the anchor and those with the anchor and at most one other distinct label. It suffices to show $F\ge5$. Fix $n\ge N=13$, put $t=n/N$, $M=1.132$, and assume $\max_i p_i^n<5$ since otherwise we are done.

## Powering the constraints

Use $X_i=p_i^t$, $A=a^t$, $B=b^t$. Then $X_i\le M$ since $M^{13}>5$, and $\sum X_i\ge7$ by Jensen because $\sum p_i=7$.

For $V=1.75$ or $1.90$ and $0\le c\le\min(.95,V-a)$ we have $A+c^t\le V$. If $a\le1$ this is immediate. Otherwise, $A^s+(V-A)^s$ is convex in $s$, with derivative at $1$ bounded above by
$$
 A(A-1)+(V-A)(V-A-1)<0.
$$
Indeed use $\log x\le x-1$, then check this convex quadratic at $A=1,M$ for both values of $V$. Taking $s=1/t$ gives $a+(V-A)^{1/t}\ge V$. In particular $A+B\le1.90$.

Remove $P$ and then $Q$ from the failure event. At one removal, write $i,i'$ for the pair, $d$ for its mass, $x=p_i$, $r_j=w_{ii'j}$ and $q_j=q_{ij}$ for each remaining point $j$. Use powered variables $D=d^t$, $X=x^t$, $Z_j=r_j^t$, $Y_j=q_j^t$. Then
$$
 Y_j\le\min(D,X-D+Z_j),\qquad \sum_j Z_j\le2D.
$$
Indeed $q_j\le\min(d,x-d+r_j)$ by greediness and intersection, and $x^t-(x-d+r_j)^t\ge d^t-r_j^t$ by convexity. The budget follows from $r_j\le d$ and $\sum r_j\le2d$ since two further omissions fit. Each $Z_j\le.80$. At the second removal $r_j\le U-a$ by disjointness of omitting $P$ and omitting $Q\cup\{j\}$, so $Z_j\le U-A$ as well.

At least one removal has at most one $Z_j>.566$. If either has two $Z_j>.70$ then the other has at most one $Z_j>.432$. Indeed these two statements use complementary thresholds summing to $M$. If $Q$ has two extensions exceeding one threshold, the corresponding unpowered masses also exceed it. Each of four points disjoint from $P$ belongs to one of those triples, so its extension of $P$ is disjoint as an event from omitting that triple, since five omissions would be needed. Their sum is at most the point marginal $\le M$. Thus at most one extension of $P$ may exceed the complementary threshold. This implication also gives the reversed assertion by contraposition.

## A correction for overlapping extensions survives powering

The decrease of failure at one removal is at least the sum over its two endpoints of
$$
 X^N-D^N/2-\sum_j(Y_j^N-Z_j^N/2).                            \tag{1}
$$
Indeed within the pair use inclusion-exclusion, and for the overlap with the remaining points use a union bound over $j$, with exact overlap $q_{ij}^n+q_{i'j}^n-r_j^n$ for each $j$.

We will improve (1) when the two largest extensions are both large. The following fact explains why a degree-13 calculation suffices even when $n/13$ is not integral.

**Lemma.** For fixed $h\ge0$, the function
$$
 E_h(s)=(s-2h)_+^n-[2(s-h)_+^t-s^t]_+^N
$$
is nonnegative and nondecreasing on $s\ge0$.

**Proof.** Convexity gives nonnegativity and vanishing on $s\le2h$. For $n=N$ or $h=0$ the difference vanishes. Otherwise, at $s>2h$ write $L(c)=2(s-h)^c-s^c$. Where $L(t)>0$,
$$
 E_h'(s)/n=(s-2h)^{n-1}-L(t)^{N-1} L(t-1).
$$
The function $L$ is positive and log-concave on $[t-1,t]$. Indeed $\log L(c)=c\log s+\log(2e^{-bc}-1)$, $b=\log(s/(s-h))$, whose second derivative is nonpositive. Therefore
$$
 L(t)^{N-1}L(t-1)\le L((n-1)/N)^N\le(s-2h)^{n-1},
$$
the last inequality by convexity of the power of exponent $(n-1)/N\ge1$. Where $L(t)\le0$ the derivative is plainly nonnegative. This proves the lemma.

For the two largest extensions, indexed by $1,2$, improve the overlap union bound by deducting their intersection. Write $t_i$ for the mass omitting $i,1,2$, and $t_0$ for that omitting both endpoints and $1,2$. The deduction charged to $i$ satisfies
$$
 t_i^n-t_0^n/2\ge(q_1+q_2-x)_+^n-(r_1+r_2-d)_+^n/2.          \tag{2}
$$
Indeed $t_0\ge(r_1+r_2-d)_+$, and intersection restricted to the mass $x-d$ omitting only endpoint $i$ gives $t_i\ge t_0+(q_1+q_2-x)-(r_1+r_2-d)$. If $q_1+q_2-x\le(r_1+r_2-d)_+$, use $t_i\ge t_0$. Otherwise the resulting lower bound increases with $t_0$.

For any exponent $m\ge2$ consider the cost
$$
 d^m/2+\sum_{j=1,2}(q_j^m-r_j^m/2)
 -(q_1+q_2-x)_+^m+(r_1+r_2-d)_+^m/2.                       \tag{3}
$$
Under $0\le r_j\le\min(K_0,d)$ and $0\le q_j\le\min(d,x-d+r_j)$, its maximum occurs at
$$
 r_1=r_2=\min(K_0,(2d-x)_+),\qquad q_j=\min(d,x-d+r_j).
$$
First increase each $q_j$ to its cap, since $q_j\le x$. Clip each $r_j$ down to $(2d-x)_+$ if needed, since $(r_1+r_2-d)_+\le r_j$ and above that cutoff $q_j$ is constant. Below the cutoff, with both entries clipped and $2d>x$, put $v=(r_1+r_2-d)_+$ and $u=(q_1+q_2-x)_+$. Then $v\le r_j$ and $u\le v+x-d$, so
$q_j^{m-1}-u^{m-1}\ge r_j^{m-1}-v^{m-1}$ by convexity. This makes each remaining derivative nonnegative.

Take $K_0=K^{1/t}$ where $K$ caps the powered extensions. The maximum of (3) at exponent $n$ is bounded by the maximum of the same expression at exponent $N$ with $x,d,K_0$ replaced by $X,D,K$. If $2d\le x$, both maxima equal $5D^N/2$. Otherwise at the unpowered maximizing entries there is a common gap $h=d-r_j=x-q_j$. Raise those entries to $t$ to obtain feasible powered entries. The unpowered cost minus the powered cost at those entries is precisely
$$
 -E_h(x)+E_h(d)/2\le0.
$$
Here the lemma is used only after symmetry of the maximizing entries, so no assumption that powered masses arise from an actual law is needed.

## One scalar test for every horizon

Let $[l,h]$ now denote the allowed interval for $D$. The leading cap $K$ is $.80$ on $P$ and $\min(.80,U-l_a)$ on $Q$, where $l_a$ lower bounds $A$. Sort the $Z_j$ decreasingly. For rank $j\ge3$ use
$$
 Y_j\le\min\{jX/(2j-2),X-l(1-2/j)\}
$$
from the budget and intersection bounds. Discard the negative half-extension term at such ranks. The following cases specify the remaining cost bounds including $D^N/2$.

* **Two extensions above $.70$.** Impose $D\ge.70$. Further cap all ranks $j\ge3$ by $X+h-1.40$ since $Z_j\le2D-1.40$. For $X\ge.90$ apply (3) in powered variables. The maximum for fixed $D$ is
$$
 \begin{cases}
 5D^N/2-2(2D-X)_+^N+(3D-2X)_+^N/2,& D\le(X+K)/2,\\
 D^N/2+2(X-D+K)^N-K^N-(X-2D+2K)_+^N+(2K-D)_+^N/2,& D\ge(X+K)/2 .
 \end{cases}
$$
The first branch is increasing by convexity, since $2D-X$ is the midpoint of $D,3D-2X$. The second is convex, since $D\ge X-D+K$, $(X-2D+2K)_+/(X-D+K)\le 2K/(X+K)\le1.6/1.7$, and $4(1.6/1.7)^{11}<2.5$. For $X<.90$ instead use (1) with two equal leading caps $K$ as described below.

* **At most one extension above $K'=.432$ or $.566$.** For every rank $j\ge2$ additionally use $Y_j\le\min((X+K')/2,X-l+K')$ and discard its negative half-extension term. For rank 2 this is the only bound used. Keep one leading entry in (1) with cap $K$.

* **At most one extension above $.70$.** Keep two leading entries with caps $K,.70$ in (1), increasing $K$ to at least $.754$ if necessary. For $X\le.85$ use the crude leading cost $5X^N/2$.

For ordinary leading entries in (1), each summand of cost with cap $k$ is maximized at $Z=\min(k,(2D-X)_+)$, $Y=\min(D,X-D+Z)$ by monotonicity. If $X\le K$ the checker simply uses $1.5X^N$ or $2.5X^N$ for one or two entries including the internal term. Otherwise use the endpoints of $[l,\min(X,h)]$ and the breakpoints $(X+k)/2$ lying inside. Below both breakpoints the cost is increasing and above both it is convex, as also holds with a single breakpoint. Between distinct breakpoints its derivative divided by $ND^{N-1}$ is
$$
 1.5-(2-X/D)^{12}-((X+.70)/D-1)^{12}.
$$
This is concave in $1/D$ and positive at both breakpoints. At the lower breakpoint the bases are $1.40/(X+.70)$ and $1$. At the upper breakpoint they are $2K/(X+K)$ and $1-2(K-.70)/(X+K)$. Thus one base is at most $1$ and the other is bounded by $1.40/1.55$ or $1-.108/(M+.754)$ respectively. Both bounds on the other base have twelfth power below $1/2$.

On $J$ charge each pair of omission mass $e$ to the opposite point of marginal $p$. The three disjoint pairs cannot each be fully drawn on the same draw, even two at a time. Summing the three masses of drawing both endpoints yields $3U-(4U-p)+a+b+e\le U$, hence $e\le\min(b,2U-a-b-p)$. For $X=p^t$ this implies
$$
 e^t\le\min(h_b,(2U-\min(X,1))/3,2U-\min(l_a,1)-l_b-\min(X,1))
$$
because $e\le b\le.95$, $a\ge\min(A,1)$ and $b\ge B$. Use this cap to the power $N$ for the singleton cost in Bonferroni.

Finally partition the range of $A$ at
$$
 0,.85,.90,.935,.95,.965,.98,.99,1,1.01,1.02,1.03,1.04,M
$$
with successive slopes $13,13,13,12.7,12.4,12.1,11.7,11.3,11.3,10.9,10.95,10.6,10.6$, and the range of $B$ at $0,.79,.83,.86,.87,.88,.90,.925,.95$. Use all positive-area intersections with the feasible region, retaining their boundaries. The region is a closed polygon and these closed cells cover it, including any vertices also cut out as isolated intersections. Clip the intervals by $B\le A$, $A+B\le1.90$. At slope $\lambda$, minimize $X^N-\lambda(X-1)$ minus the relevant costs on $l\le X\le M$ for each pair endpoint and $0\le X\le M$ for each singleton. In order $P,Q$, the second-entry caps are the full leading cap paired with $.432$ in either order, or $.70$ paired with $.566$ in either order. Indeed, if either second entry exceeds $.70$ the complementary threshold is $.432$. Otherwise both second entries are at most $.70$ and at least one is at most $.566$. Since $\sum X_i\ge7$, twice the first minimum plus twice the second plus three times the singleton minimum lower bounds $F$.

Run `python3 -IB power.py`. The `weak` test gives a minimum above $5.00135$. It splits at affine comparisons, lower bounding positive multiples of powers by tangents and negative multiples by chords. The resulting affine lower bounds attain their minima at interval endpoints. The checker retains every terminal interval in its adaptive subdivision and uses integers and rationals only.
