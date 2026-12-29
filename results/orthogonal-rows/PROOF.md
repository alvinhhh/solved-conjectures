# How many whole rows must change in an orthogonal trade?

For an odd prime $p$, let $B_p(k)$ have entry $kr+c$ in cell $(r,c)$ over $\mathbb F_p$. Take $k\ne0,1$. Replace row $r$ of $B_p(1)$ by row $\pi(r)$, where $\pi$ is a nonidentity permutation. Minimize the number of moved rows over both $\pi$ and $k$, subject to the new square being orthogonal to $B_p(k)$. Write $\mu(p)$ for this minimum. A nonzero translation of all rows works. In particular $\mu(3)=3$, since the only admissible slope at three is $2$ and no two-row move is possible. For $p\ge5$ the subgroup construction below gives a proper support of at most $p-1$ rows.

Cavenagh, Donovan and Demirkale ask if this minimum is bounded, immediately after [Theorem 15, p. 7](https://www.combinatorics.org/ojs/index.php/eljc/article/download/v24i3p15/pdf/#page=7) of *Orthogonal Trades in Complete Sets of MOLS* ([preprint, after Theorem 4.4](https://arxiv.org/pdf/1607.04429v2#page=8)). Their Theorem 17 gives an upper bound of order $\log p$ using $k=2$.

**Theorem.** There is no uniform bound. For each fixed integer $B\ge 2$ the set of primes with $\mu(p)>B$ has a positive rational natural density $\delta_B$ among the primes. These densities tend to zero as $B$ tends to infinity.

In particular the obstruction allows the slope to be chosen separately for each prime. Changing variables $r\mapsto \ell r$ also covers permutations of $B_p(\ell)$ keeping orthogonality to $B_p(k)$ for any distinct nonzero $\ell,k$. Equivalently, $\mu(p)$ is the minimum distance from a linear orthomorphism to a different orthomorphism. Indeed $\phi=\pi/k$ and $\phi-\mathrm{id}$ are permutations exactly when $\pi$ and $\pi-k\,\mathrm{id}$ are permutations. The distance to $r\mapsto r/k$ is the support size of $\pi$. This restriction to a linear member matters in comparing with [Allsop and Wanless, Theorem 3](https://arxiv.org/pdf/2103.02153), which allows two arbitrary orthomorphisms.

## 1. A finite list of patterns

The two symbols at $(r,c)$ differ by $\pi(r)-kr$. For fixed $r$ all pairs with this difference occur exactly once. Thus orthogonality is equivalent to the bijectivity of $\pi-k\,\mathrm{id}$. In that case
$$
 \tau(r)=\frac{kr-\pi(r)}{k-1}
$$
is a permutation with the same support as $\pi$. Take any orbit on this support under the two permutations. Its $m$ elements $x_i$ are distinct, and the induced permutations $P,Q$ act transitively together. They satisfy
$$
 t x_i-x_{P(i)}=(t-1)x_{Q(i)},\qquad t=k. \tag{1}
$$
Here $2\le m\le B$ for any solution under the proposed bound. Conversely a transitive pair on $m\ge2$ indices and a solution of (1) with distinct coordinates give the two permutations on these coordinates. Extend each by the identity elsewhere. If $t\ne0,1$, any fixed point of one permutation would be fixed by the other, contradicting transitivity. Hence precisely $m$ rows move. This formulation uses the same permutation condition as [Sections 3–4 of the original paper](https://arxiv.org/pdf/1607.04429v2#page=5).

Use $P,Q$ also for the matrices sending a vector $x$ to $(x_{P(i)})_i$ and $(x_{Q(i)})_i$. Fix one index $b$. Put
$$
 M(t)=tI-P-(t-1)Q,\quad A(t)=M(t)+E_{bb},\quad D(t)=\det A(t)\in\mathbb Z[t].
$$
The rows and columns of $M$ sum to zero. Thus $A(t)y=0$ is equivalent to $M(t)y=0$ and $y_b=0$, by summing the equations. Subtracting $x_b$ from every coordinate of a solution of (1) preserves distinctness and gives such a vector. So $D(k)=0$ is necessary. No division by $m$ is involved. Since $\det M=0$, expansion in the altered entry identifies $D$ with the principal cofactor at $b$.

## 2. Real rigidity and one simultaneous prime obstruction

For a real solution of (1), squaring $x_{P(i)}=t x_i-(t-1)x_{Q(i)}$ and summing gives
$$
 t(t-1)\sum_i(x_i-x_{Q(i)})^2
 =\sum_i\bigl(x_{P(i)}^2-t x_i^2+(t-1)x_{Q(i)}^2\bigr)=0.
$$
For every real $t\ne0,1$ this forces $x_i=x_{Q(i)}$, hence $x_i=x_{P(i)}$. Transitivity makes the vector constant. Grounding at $b$ makes it zero. Consequently $D$ is nonzero and has no real roots other than possibly 0 and 1.

Multiply the determinants for the finite list of transitive pairs on $2,\ldots,B$ indices. Remove all factors $t$ and $t-1$. These factors are monic, so the resulting polynomial $F$ is integral, nonzero and has no real root. A trade moving at most $B$ rows still implies $F(k)=0$ modulo $p$.

If $F$ is constant, omit its finitely many prime divisors. Otherwise let $L\subset\mathbb C$ be its splitting field over $\mathbb Q$. Complex conjugation fixes none of its roots. Omit finitely many primes so that $L$ is unramified at $p$, the leading coefficient is a unit and the distinct roots remain distinct on reduction. This is possible by taking the square-free part over $\mathbb Q$, clearing denominators and excluding its discriminant and the primes in the scalar factorization. At a prime of $L$ over $p$, Frobenius raises reduced roots to their $p$th powers. The reduction of a root lies in $\mathbb F_p$ exactly when Frobenius fixes that root.

By the [Chebotarev density theorem, Milne, Theorem 8.31](https://www.jmilne.org/math/CourseNotes/ANT.pdf#page=149), the primes with Frobenius conjugate to complex conjugation have positive natural density. For all these primes outside the finite exceptions there is no root. It is essential to use the splitting field of the **whole** product, since separate positive-density sets need not intersect. This proves unboundedness and positive lower density. Every cycle on these roots has length two, so the same obstruction on this set of primes holds over every odd-degree extension of $\mathbb F_p$.

The [ideal-counting proof](IDEALS.md) gives unboundedness without using a density theorem. The precise density requires a further test because a determinant root might force coincident coordinates.

## 3. Exact density

For each pattern factor its determinant over $\mathbb Q$, ignoring constants, $t$ and $t-1$. For every remaining irreducible factor $h$, work over $\mathbb Q[t]/(h)$. Retain $h$ for that pattern exactly when every row $e_i^T-e_j^T$ with $i<j$ increases the rank of $A$ when appended **individually**. Let $H$ be the product of all distinct retained factors over all patterns, scaled to primitive integer polynomials. An empty product is one.

Outside finitely many primes, for every $k\ne0,1$ in $\mathbb F_p$,
$$
 H(k)=0
 \quad\Longleftrightarrow\quad
 \text{a trade moving at most }B\text{ whole rows exists at slope }k. \tag{2}
$$
Indeed, all the ranks specialize correctly at any root of $h$ modulo $p$. For each minor polynomial $g$, divisibility by $h$ forces vanishing there after denominators are cleared. Otherwise a Bézout identity over $\mathbb Q[t]$ gives an integer combination with polynomial coefficients equal to a nonzero integer, so vanishing is impossible away from its prime divisors. There are only finitely many tests. Exclude also the primes dividing scalar factors in the determinant factorizations. Every admissible determinant root then comes from one of the tested factors.

The rank test says that the kernel is not contained in any coordinate equality hyperplane. If it passes, each such equality covers at most a $1/p$ fraction of the kernel. For $p>\binom B2$ the union leaves a vector with distinct coordinates. If one test fails, the corresponding equality holds on the whole kernel. This proves (2) by Section 1.

Let $G$ be the Galois group of the splitting field of $H$ acting on its root set $\Omega$. Exclude also the finitely many primes dividing $H(0)H(1)$. The same Frobenius argument now gives
$$
 \delta_B = \frac{|\{\sigma\in G:\operatorname{Fix}_{\Omega}(\sigma)=\varnothing\}|}{|G|}.
$$
For $H=1$ this is one. Otherwise complex conjugation belongs to the numerator. This gives the positive rational density asserted in the theorem.

For an upper bound use the familiar near-linear construction. See [Niederreiter and Winterhof](https://doi.org/10.1016/j.disc.2004.12.011) and [Fear and Wanless, Lemma 4 and Theorem 1](https://arxiv.org/pdf/2101.00859#page=3) on orthomorphisms that differ from a linear map on one cyclotomic class. The following formula works for every divisor $\ell>2$ of $p-1$, even $p-1$ itself. In that last case the permutations are linear on the whole field.

Choose $u$ of order $\ell$ in $\mathbb F_p^\times$. On the subgroup generated by $u$, use $\pi(x)=ux$ and $\tau(x)=u^2x$ and extend by the identity. Equation (1) holds for $k=u/(1+u)$, which is neither zero nor one. Thus $\mu(p)\le\ell$. Applying this with all odd primes $\ell\le B$, equidistribution of primes in the reduced residue classes modulo the product of the odd primes up to $B$ gives
$$
 \delta_B\le\prod_{3\le\ell\le B,\ \ell\ {\rm prime}}\left(1-\frac1{\ell-1}\right)\longrightarrow0,
$$
by divergence of the sum of the reciprocals of the primes. This proves the last assertion. In particular the minimum has a limiting probability distribution on the positive integers with unbounded support.

The [short cycle constructions](TAIL.md) give a faster tail bound, identify the first exact densities and show convergence of every positive real moment.

## 4. Two consequences

**Size of arbitrary orthogonal trades.** For every $C>0$, on a set of primes of positive density every nonempty orthogonal trade in this system has more than $C\log p$ cells, uniformly over the two slopes. Here and below logs are natural. The trade need not permute whole rows.

Normalize the first slope to one. Fix $B\ge3$ and take a prime with $\mu(p)>B$. In the original trade every used symbol occurs $d_s>B$ times by [Theorem 12 of Cavenagh, Donovan and Demirkale](https://www.combinatorics.org/ojs/index.php/eljc/article/download/v24i3p15/pdf/#page=6). To see the reduction, write the cells of symbol $s$ as $(r,s-r)$ on a row set $R$. In the mate the same symbol uses those rows and columns, so its cells are $(r,s-\pi(r))$ for a permutation of $R$ without fixed points. Orthogonality preserves the set of partner symbols on these cells. Thus $\{kr-\pi(r):r\in R\}=(k-1)R$. Extending $\pi$ by the identity gives a whole-row trade.

Use the symbols occurring in the trade as vertices. Form a directed edge $s\to u$ for each changed cell with new symbol $s$ and old symbol $u$. Each vertex has indegree and outdegree $d_s$. Moreover the sum of the old entries $r+c$ along cells newly containing $s$ is $d_s s$ modulo $p$, because the same rows and columns formerly contained $s$. Thus the outdegree Laplacian kills the vector of symbol labels modulo $p$. Each weak component is strongly connected by degree balance. Ground at a vertex $b$ in one component. The principal minor is positive and at most $\prod_{s\ne b}d_s$ in that component. Indeed, expand each remaining row as a sum of $e_s^T-e_u^T$ with column $b$ deleted. A choice of outgoing edges containing a cycle gives zero by summing its rows. All other choices lead to $b$ and give determinant one by ordering by distance to $b$. Such a choice exists by connectivity. Subtracting the label of $b$ from every label gives a nonzero modular kernel vector after deletion, since each component contains at least two symbols. Therefore $p$ divides the minor. This is the trade-matrix argument underlying the original size bound.

Writing $T$ for the trade, and using the decrease of $\log x/x$ for $x\ge3$, gives
$$
 \log p\le \sum_s\log d_s < \frac{\log B}{B}\sum_s d_s =\frac{\log B}{B}|T|.
$$
Choose $B/\log B>C$. This gives an unbounded ratio along a subsequence, without a claim of divergence on all primes.

**Typical slope at each large prime.** For $p>4^{B-1}$ the number of slopes admitting a trade on at most $B$ whole rows is at most
$$
 \sum_{m=2}^B (m-1)m\,m!.
$$
For any transitive pair of size $m$, the cofactor at $t=2$ is a nonzero integer of absolute value at most $4^{m-1}$ by the row norm bound and Hadamard's inequality. So its polynomial is nonzero modulo $p$ and has at most $m-1$ roots. Fix the ground index. The relabelings that fix it act freely on transitive pairs because a commuting relabeling fixing one index fixes its whole orbit. Thus there are at most $(m!)^2/(m-1)!=m\,m!$ patterns up to such relabelings. With $0<\varepsilon<1$ fixed and $B=\lfloor(1-\varepsilon)\log p/\log\log p\rfloor$, the displayed sum is at most $B^3 B^B=p^{1-\varepsilon+o(1)}$. The exceptional fraction tends to zero.
