# Sharpness and an exact criterion for other prefixes

[Main result](README.md) · [Proof of Conjecture 1.5](PROOF.md)

These supplementary arguments are written proofs. The formal theorem covers the permuted-prefix conclusion down to $n=k+1$.

## Why n = k can fail

Take $k\ge5$, $n=k$ and reverse the prefix masses. In units of $w=2^{-k}$ these masses are $2,4,8,\ldots,2^{k-1}$. Take the mean of the first two atoms, then singletons $3,\ldots,k-1$, then the mean of $k,k+1$ and the mean of the infinite tail from $k+2$. The assigned error in those units is $4/3+1/3+1=8/3$.

If an optimal code started with $a_i=i$ through $k-3$, those cells would be singletons. This follows inductively from the centroid property and the absence of any unassigned smaller atom. The last three cells must therefore cover all integers from $k-2$ onward. Merging $k-2,k-1$ would cost at least $16/3$, so $k-2$ is alone and only two cells remain.

If $k-1$ is alone as well, the last tail costs $4$. If that next cell is a pair, its cost plus the last tail is at least $16/17+2>8/3$. If it has at least three atoms, just the first three cost at least
$$
\min_z(16z^2+(z-1)^2+(z-2)^2/2)=97/35>8/3.
$$
All cases are impossible.

This proves that $k+1$ is the best uniform threshold for every $k\ge5$. Existence for real codes was proved in the [main argument](PROOF.md).

## An exact criterion without the permutation

The source [Gomez, Martinez, Roychowdhury, Salazar and Vallez, Conjecture 1.5 and §5](https://arxiv.org/html/2305.02372v1) imposes a permutation on the positive prefix and exhibits a failure without it. The following test describes what happens for every prefix.

Let $p_j>0$ on $j=1,2,\ldots$ sum to 1, and assume only $p_j=2^{-j}$ for $j\ge k$, $k\ge2$. For a given $n\ge k+2$ let $r=n-3$, $D=2^{-r}/3$, and
$$
H_j=\frac{p_jp_{j+1}}{p_j+p_{j+1}},\qquad h=\min_{1\le j<k}H_j .
$$
Among sets of at most $n$ real representatives, minimize the squared nearest-representative error. The following statements hold.

1. **Every** optimum begins with the means $1,\ldots,r$ if and only if $h>D/2$.
2. **Some** optimum begins with those means if and only if $h\ge D/2$, in which case the optimal error is $D$.
3. If $h=D/2$, the optimal partitions consist exactly of the initial-singleton solutions and the one-pair alternatives described below at indices attaining $h$.

Consequently the full initial-means property for all $n\ge k+2$ holds precisely when $h>2^{-k}/3$. Every strictly positive prefix eventually has the property. The permutation case satisfies $h\ge2^{1-k}/3$ and hence answers the original question. For a nonpermutation with the property take $k=3$, $p_1=p_2=3/8$.

### Proof of the criterion

Optimal sets exist. Compactify the range of each of $n$ coordinates to $[1,\infty]$ after projecting points below 1 to 1, and take a convergent subsequence of a minimizing sequence. Apply Fatou's lemma to the nonnegative atomwise errors. At least one limiting coordinate is finite, and discarding infinite coordinates leaves a minimizing set. Every representative of an optimum has a strictly nearest atom, since otherwise moving it to a positive-error atom improves the cost. There are exactly $n$ distinct centers. Nearest cells in order, with ties consistently broken, are consecutive, and centroids uniquely minimize the assigned loss by completing the square. The second moment is finite. Conversely any partition into at most $n$ such cells gives an upper bound from its centroids, with equality for an optimal assigned partition. In an optimum a positive-mass tie cannot occur. Shifting the tied atom from one cell to the other would leave two nonempty optimal assigned cells but change their means. Having means $1,\ldots,r$ first is therefore equivalent to isolating the first $r$ atoms, by induction from the left.

For the ordinary dyadic law on $1,2,\ldots$ the optimal errors for $1,2,3,4$ representatives are $2,2/3,1/3,1/6$. These are also consequences of [Cabasag et al., §4.10](https://arxiv.org/html/2008.03255v3). For a direct check, write $V_q$ for the error with $q$ centers. The conditional tail after $m$ is the original distribution translated by $m$, with mass $2^{-m}$. The mean and variance of the law are both 2 by the geometric series. If the first cell has length $m$ and error $E_m$, its optimal continuation with $q-1$ centers costs $2^{-m}V_{q-1}$. Minimizing $E_m+2^{-m}V_{q-1}$ gives $V_q$, since the cells of an optimum are consecutive and candidate partitions give upper bounds. Directly $E_1=0$, $E_2=1/6$, $E_3=13/28$ and $E_4=97/120$. Since $E_m$ is nondecreasing, lengths $m\ge4$ cannot compete even at $q=2$. Comparing the shorter cuts gives the values above, with optimal first lengths $2$ for $q=2$, $1$ or $2$ for $q=3$, and $1$ for $q=4$.

With the first $r$ atoms isolated the remaining dyadic tail is a translated copy of this law of total mass $2^{-r}$. Its three-center minimum gives $D$. This supplies an upper bound for the original problem, and all partitions satisfying the prefix must cost at least $D$. These initial-singleton solutions use either optimal three-cell tail partition.

For indices $k\le j\le r$ the adjacent pair cost is $2^{-j}/3\ge D$. For any consecutive cell its loss is at least the sum of the $H_j$ for all internal adjacent pairs. Indeed, adding $j+1$ to a block ending at $j$, of mass $W$ and centroid $c$, increases the minimized loss by
$$
\frac{Wp_{j+1}}{W+p_{j+1}}(j+1-c)^2\ \ge\ H_j
$$
since $W\ge p_j$ and $c\le j$. This lower bound holds on any finite initial part of an infinite cell as well.

Suppose $h\ge D/2$. Each unseparated adjacency with left index at most $r$ therefore costs at least $D/2$ in this bound. There cannot be two such adjacencies in an optimum, since a finite prefix covering them already costs at least $D$ and the remaining infinite support has positive error. If the only such index is $r$, its cell must end at $r+1$. Extending it would also include the next adjacency, with $H_{r+1}=D/2$, again impossible. There are just two types of exception to the prefix.

- If $j<r$, pair $j,j+1$, leave the other atoms through $r$ as singletons and use four representatives after $r$. The minimum assigned loss with this pattern is $H_j+2^{-r}V_4=H_j+D/2$.
- If $j=r$, isolate the first $r-1$ atoms, pair $r,r+1$ and use three representatives after $r+1$. The minimum assigned loss is $H_r+2^{-r-1}V_3=H_r+D/2$.

Both types cost at least $D$, with equality exactly at an index attaining $H_j=D/2$, using optimal remaining tail partitions. The competing assignments therefore identify the global minimum and all minimizers under $h\ge D/2$. In particular every candidate achieving $D$ must have those cells under nearest assignment. If $h<D/2$, the indicated one-pair pattern at an index attaining the minimum has assigned cost strictly below $D$, so no optimal code can satisfy the initial-means property. This completes the proof.
