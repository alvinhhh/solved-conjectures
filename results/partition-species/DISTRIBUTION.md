# Block and rank fluctuations of a uniform natural class

Put $r=W(2n)$, $x=e^r$, $\sigma=\sqrt{x/(1+r)}$ and $\tau=x^{1/4}$. Choose a class uniformly from the $a_n$ unlabelled normal diagrams. Write $M$ for its number of blocks and $U,V$ for the numbers of blocks meeting only the lower and only the upper row respectively. In the directed model $U,V$ count empty rows and empty columns, and the rank is $R=M-U-V$.

**Theorem.** The three coordinates
$$
\left(\frac{M-x}{\sigma},\frac{U-\sqrt x}{\tau},\frac{V-\sqrt x}{\tau}\right)
$$
converge jointly to independent standard Gaussians. In particular $(R-x+2\sqrt{x})/\sigma$ tends to a standard Gaussian.

The block normalization agrees with the ordinary partition limit of
L. H. Harper, *Stirling behavior is asymptotically normal*, Annals of
Mathematical Statistics 38 (1967), 410–414. Here a class gets weight
one regardless of its number of labelled representatives. The proof
uses the estimates in [the enumeration argument](GROWTH.md) to transfer
the sampling law and to handle simultaneous empty rows and columns.

## Passing to a simpler probability law

Up to $o(1)$ in total variation on graph classes one can use the following experiment.

1. Choose central $m$ with weights $D_m=m^{2n}/m!$, where $|m-x|\le\sqrt n\log n$.
2. Choose $n$ distinct cells of an $m$-square uniformly conditional on every label having total degree at least two. Forget the vertex labels.

Indeed classes with a singleton–singleton component have probability $o(1)$. For the remaining classes the identity term of Burnside weights a class by $1/|\operatorname{Aut}|$, at most one, while the entire omitted weight is $o(1)$ of the total by (4) and the tail estimates of GROWTH.md. Equation (3) and its proof show that discarding singletons and allowing failed normality among graphs of minimum degree two changes only $o(1)$ of the mass. Finally the count for the second step divided by $m!$ is proportional to $D_m$ times a common factor up to $1+o(1)$ uniformly in the central range, by the uniform variation bound for $Q_m$. All comparisons refer to normalized measures and remain valid on forgetting labels.

The first coordinate tends to the stated Gaussian by a direct lattice sum. With $h(t)=2n\log t-t\log t+t$ one has $h'(x)=0$, $h''(x)=-1/\sigma^2$ and $h'''(t)=O(r/x^2)$ in the central range. The cubic error is $o(1)$ uniformly throughout that range, and Stirling gives
$$
D_m=(1+o(1))\frac{e^{h(x)}}{\sqrt{2\pi x}}
\exp(-(m-x)^2/(2\sigma^2)).
$$
The mesh $1/\sigma$ tends to zero and the rescaled range exhausts the real line.

## Missing rows and columns in the second step

Work uniformly in central $m$ and write $G$ for all degrees at least two, $\lambda=2n/m$, $p=e^{-\lambda/2}$ and $\mu=mp=\sqrt{x}+O((1+\log n)^C)$ for an absolute $C$. Fix $k$ rows and $l$ columns with disjoint label sets and let $H$ denote that they are all empty. When $k+l\le n^{1/3}$,
$$
\Pr(H\mid G)=p^{k+l}(1+o(1))
\tag{5}
$$
uniformly. For any $k,l$ the upper bound $O(n)p^{k+l}$ holds. Overlapping label sets contribute zero under $G$.

For the unconditional probability, the ratio of the two binomial coefficients for choosing $n$ cells is at most $((1-k/m)(1-l/m))^n\le p^{k+l}$. Dividing by $\Pr(G)=F_m(1+o(1))$ gives the general bound. For $k+l\le n^{1/3}$ the logarithm of the unconditional probability differs from $-(k+l)n/m$ by at most
$$
O\left(\frac{n(k+l)^2}{m^2}+\frac{n^2(k+l)}{m^3}\right)=o(1).
$$
Indeed expand the sum of the $n$ logarithms of $1-(m(k+l)-kl)/(m^2-t)$, $0\le t<n$.

Conditionally on $H$, test first the labels having both copies in the remaining rectangle. Their probability of passing is $F_m(1+o(1))$. To see this, apply the uniform rectangle bound preceding (1) with $L\le n^{1/3}$ and $N=n$. Its relative error is $O_*(n^{-2/3})$. For each of the $k+l$ exceptional labels its one remaining side has degree at most one with probability $O((1+\log n)p)$ by the hypergeometric probabilities for zero and one. Expose that side when this happens and drop any label touched by its possible unique edge. Reapplying the same rectangle estimate on the rest bounds the probability of this failure together with passage of the original two-sided tests by $O(F_m(1+\log n)p)$. Summing over $k+l$ loses only $o(F_m)$, proving (5).

For fixed $s,t>0$ put $a=e^{s/\tau}-1$, $b=e^{t/\tau}-1$. Expand the nonnegative terms of the binomial transform
$$
\mathbb E[(1+a)^U(1+b)^V\mid G]
=\sum_{k+l\le m}\frac{(m)_{k+l}}{k!l!}a^k b^l\Pr(H\mid G).
$$
For $k+l\le n^{1/3}$ the falling factorial equals $m^{k+l}(1+o(1))$ uniformly. The tail is bounded by $O(n)e^{-n^{1/3}}\exp(e\mu(a+b))=o(1)$ by the general bound and multiplying by $e^{k+l}$. Thus the transform is $(1+o(1))\exp(\mu(a+b))$. After centering the two coordinates by $\sqrt x$ and scaling by $\tau$, their moment generating function tends to $\exp((s^2+t^2)/2)$.

Convergence throughout the positive quadrant suffices. Tilt the centered and scaled law by the exponential of the sum of its two coordinates, normalizing to mass one. Its moment generating function now converges on a neighborhood of zero to that of the correspondingly tilted Gaussian, so the tilted laws converge weakly. Undoing the tilt gives convergence against compactly supported continuous functions, and the limiting Gaussian has mass one, yielding weak convergence. This argument works along every sequence of central $m$, hence the conditional convergence is uniform there. Combining the two steps gives joint independence in the limit, for instance by conditioning characteristic functions on $m$. The rank assertion follows from $\tau/\sigma\to0$.
