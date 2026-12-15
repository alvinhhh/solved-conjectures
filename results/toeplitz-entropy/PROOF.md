# A binary Toeplitz matrix with high output entropy

Raphael Clifford, Markus Jalsenius and Benjamin Sach ask in [The complexity of computation in bit streams, Conjecture 1, p. 16](https://arxiv.org/pdf/1504.00834#page=16) for a binary Toeplitz matrix of height $h$ and width $\alpha h\lg h$ whose product with independent fair bits has entropy at least $\gamma h\lg h$. Here $\lg$ denotes base two logarithm. Products are ordinary integer matrix products.

**Theorem.** Take $\alpha=1$ and $\gamma=1/12$. More precisely, let $h$ be a positive integer and $W=\lfloor h\lg h\rfloor$. There is an explicit binary Toeplitz matrix of size $h\times W$ with a set of at least $h\lg h/12$ columns having distinct subset sums. The same construction gives at least $\tfrac14 h\lg h-O(h)$ such columns.

The [sharp asymptotic bound](SHARP.md) uses a second construction. It gives $(1/2-o(1))h\lg h$ bits, with the best possible leading constant.

This gives the premise of [Theorem 1 of the same paper](https://arxiv.org/pdf/1504.00834#page=4). The construction is deterministic. The [related random partial circulant question](https://mathoverflow.net/questions/176987/a-conjecture-about-the-entropy-of-matrix-vector-products) asks about a different distribution on matrices.

## A binary polynomial with a useful root

Let $p(z)=1+z^2+z^3$. Since $p(-2)=-3$ and $p(-\sqrt2)=3-2\sqrt2>0$, there is a real root $\rho<-\sqrt2$. Put $B=\rho^2>2$. A polynomial $\sum_b e_b B^b$ with $e_b\in\{-1,0,1\}$ vanishes only if every coefficient vanishes. Otherwise the highest nonzero term strictly dominates the sum of the absolute values of the preceding terms, since $\sum_{i<k} B^i<B^k$.

Consequently, for any positive integer $q$, no nonzero polynomial supported on exponents

$$
a+2bq,\qquad 0\le a<q,\quad b\ge0,
$$

with coefficients in $\{-1,0,1\}$ is divisible by $p(z^q)$. Indeed write the polynomial uniquely as $\sum_{a<q}z^a D_a(z^q)$. If it is $p(z^q)R(z)$, split $R$ into the same residue classes. This gives $D_a=p R_a$ for each $a$. But each $D_a$ has only even powers, so evaluating at $\rho$ forces its coefficients to be zero.

## Filters with nested factors

Set $q_j=4^j$ and

$$
P_j(z)=\prod_{0\le i<j}p(z^{q_i}).
$$

In particular $P_0=1$. Uniqueness of base-four digits shows $P_j$ has only zero and one as coefficients. The exponents present are exactly the numbers with at most $j$ base-four digits from $\{0,2,3\}$. Its degree is $q_j-1$.

Fix the number $J$ of filters. Take input polynomials $X_0,\ldots,X_{J-1}$ with binary coefficients supported on the allowed exponents $a+2b q_j$. The output

$$
Y(z)=\sum_j P_j(z)X_j(z)
$$

determines the entire list. For two lists giving the same output, take the least index $j$ where they differ. Cancel the nonzero common factor $P_j$ from the resulting difference equation. Every later term is divisible by $p(z^{q_j})$, so $X_j-X'_j$ must also be divisible by it. The preceding paragraph makes that impossible. This also covers the last block, when the later sum is zero.

## Placing every filter on one Toeplitz matrix

The case $h=1$ is empty. For $h\ge2$ take all indices $j=0,\ldots,J-1$ with $2q_j\le h$. Thus $2\cdot4^{J-1}\le h<2\cdot4^J$. In particular

$$
J\le\lfloor\lg h\rfloor,\qquad \lg h<2J+1\le3J.
$$

Hence $Jh\le W$. Rows and columns start at zero. Place the blocks in reverse order by putting $b_j=J-1-j$. For each integer $d$, set the diagonal value $u_d$ equal to $[z^{d+b_jh}]P_j$ whenever $0\le d+b_jh<q_j$ for some selected $j$, and zero otherwise. The windows are disjoint because $q_j\le h/2$. Define $M_{i,c}=u_{i-c}$.

In block $j$ select columns $c=b_jh+r$ with $0\le r<L_j=h-q_j+1$ and $\lfloor r/q_j\rfloor$ even. These are precisely the allowed exponents below $L_j$. The entry in row $i$ is $[z^{i-r}]P_j$, interpreted as zero outside the support. Indeed, if $b_s<b_j$, then $i-r+(b_s-b_j)h\le-1$. For $b_s>b_j$ the index is at least $h-r\ge q_j>q_s-1$ because $s<j$. No other window contributes. Also $r+q_j-1<h$, so the ordinary product is fully visible in the $h$ rows. Polynomial decoding still uses increasing $j$.

The selected columns give exactly the coefficient vectors of $z^r P_j$. By injectivity they have distinct subset sums. Alternating blocks of $q_j$ allowed and $q_j$ disallowed exponents begin with an allowed block, so at least $L_j/2$ positions in this prefix are allowed. As $L_j\ge h/2$, the total count $K$ satisfies

$$
K\ge Jh/4\ge h\lg h/12.
$$

More precisely $K\ge (Jh-\sum_{j<J}q_j)/2$. Here $\sum_{j<J}q_j=(4^J-1)/3<2h/3$ and $J>(\lg h-1)/2$. This gives $K>h\lg h/4-7h/12$.

## Entropy

Condition on every input bit outside the selected columns. Their contribution is now a fixed translation. The remaining $K$ independent fair bits produce $2^K$ different outputs of equal probability, so the conditional entropy is exactly $K$ bits. Removing the conditioning can only increase entropy. This proves the conjecture.

## The full packets and the fiber bound

For the selection used in Lean, keep just
$$
r=a+2bq_j,\qquad 0\le a<q_j,\qquad 0\le b<\lfloor h/(2q_j)\rfloor .
$$
Then $r+q_j<h$ and each such column belongs to the selection above. For $u=h/(2q_j)\ge1$ we have $\lfloor u\rfloor\ge u/2$, so there are at least $h/4$ columns per group even after this restriction.

Let $K$ be the count for either selection. For any output, fixing the other $W-K$ bits leaves at most one preimage by the decoding argument. Its probability is at most $2^{-K}$. Thus for the response $f$ the entropy satisfies
$$
H(f(X))=2^{-W}\sum_{x\in\{0,1\}^W}
\lg\frac{2^W}{|\{y:f(y)=f(x)\}|}\ \ge K .
$$
Each summand uses the size of a nonempty fiber. For $h=1$ the unique empty input gives entropy zero.
