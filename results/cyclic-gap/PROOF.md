# A polynomial gap between cyclic and abelian Cayley hosts

For a finite nonempty simple graph $X$, let $\eta(X)$ be the minimum order of an abelian group admitting a Cayley graph that contains an induced copy of $X$. Use $\eta_{\rm cyc}(X)$ when the group must be cyclic. Connection sets are inverse closed and omit zero. The two minima exist, for instance by assigning the vertices distinct powers of two modulo a sufficiently large integer. The positive differences are distinct by their 2-adic valuations and odd parts, so each unordered pair can be handled separately.

The ratio is unbounded. This answers [Fokam Souop and Bitjoka, Problem 7, p. 21](https://arxiv.org/pdf/2609.01486v3#page=21), repeated as [Problem 4, p. 15](https://arxiv.org/pdf/2611.38607v1#page=15). We resolve the boundedness question. A characterization of the graphs having equality is a separate problem.

**Theorem.** For $V=\mathbb F_2^r$, put $N=2^r$. Form a random graph $X$ on $V$ by choosing independent unbiased bits $\xi_a$ for $a\in V\setminus\{0\}$, with distinct $x,y$ adjacent exactly when $\xi_{x-y}=1$. With probability $1-2^{-\Omega(N)}$, $X$ is connected, $\eta(X)=N$, and **every** abelian Cayley host on a group $H$ of order $m$ satisfies
$$
                     m^4 |H[2]| \ \ge\ N^5/432,             \tag{1}
$$
where $H[2]=\{z\in H:2z=0\}$. In particular
$$
          \eta_{\rm cyc}(X)\ \ge\ 864^{-1/4} N^{5/4}.
$$
For a fixed $C$, any host of order at most $CN$ must have at least $N/(432C^4)$ elements killed by doubling.

The proof uses two facts. First, predicting the source difference from the host difference on three quarters of the pairs costs the order in (1). Second, an induced embedding of this random graph allows such prediction with high probability, simultaneously over all candidate labelings. Counting the full labelings would be too expensive. A sparse sample retains enough witnesses to rule out all bad labelings at once.

## 1. Differences of partial bijections

Let $A\subseteq V\times H$ project injectively to each coordinate. Write $h=|H[2]|$. For every nonempty $B\subseteq A$,
$$
                        |B-B|^2 h\ge |B|^3.                \tag{2}
$$

Here is a direct proof. Let $E$ count ordered quadruples $x,y,x',y'\in B$ with $x-y=x'-y'$. Cauchy–Schwarz gives $|B|^4\le |B-B| E$. Record just
$$
                       (d,y')=(x'-y,y').
$$
These determine $d-y'=x-2y$. Its first coordinate determines $x$, since $2V=0$ and the first projection is injective. Its second coordinate then leaves at most $h$ choices for $y$, since the second projection is injective and any nonempty doubling fiber in $H$ is a coset of $H[2]$. Finally $x'=d+y$. Thus $E\le h|B-B||B|$, as required.

This is a torsion argument for graphs of injections. Compare [Sanders, Proposition 2.2 and the proof on p. 6](https://arxiv.org/pdf/1901.03109v2#page=3), which treats sumsets and dilates. One may also derive (2) by applying [Plünnecke's inequality in the form of Petridis, Theorem 1.1](https://arxiv.org/pdf/1101.3507v3#page=1) to $B,-B$ and using that $Z-\{2b:b\in B\}$ has size at least $|Z||B|/h$ for every $Z\subseteq B$. We make no priority claim for this additive observation.

## 2. Predicting a difference

Fix an injection $f:V\to H$, write $p_x=(x,f(x))$ and choose a function $\rho:H\to V$. Call $(x,y)\in V^2$ correct when
$$
                   \rho(f(x)-f(y))=x-y.
$$
Suppose at least $3N^2/4$ ordered pairs are correct, allowing the diagonal. Put $W_x=\{y:(x,y)\text{ is correct}\}$, and take $B$ to consist of the $p_x$ with $|W_x|\ge5N/8$. Then $|B|\ge N/3$, since
$$
             3N^2/4\le\sum_x |W_x|\le N|B|+(5N/8)(N-|B|).
$$
Every two selected rows have at least $N/4$ common correct partners.

All correct differences $p_x-p_y$ lie in $D=\{(\rho(b),b):b\in H\}$, which has size $m$. Fix one pair representing each difference $p_x-p_{x'}\in B-B$. Each $y\in W_x\cap W_{x'}$ represents this difference as
$$
                     (p_x-p_y)-(p_{x'}-p_y).
$$
These are distinct ordered pairs in $D^2$ as $y$ varies. Different differences use disjoint pairs. Consequently $|B-B|N/4\le m^2$. By (2),
$$
                    N^3/27\le |B|^3\le 16 h m^4/N^2.
$$
This proves (1) from the prediction hypothesis.

## 3. Small certificates for failed prediction

For a fixed $H,f$, put ordered pairs into columns indexed by $b=f(x)-f(y)$. Their rows are $a=x-y$. For each nonempty column let $\rho(b)$ be a most frequent row, breaking ties arbitrarily. In particular $\rho(0)=0$. Suppose more than $N^2/4$ pairs are incorrect and $m\le N^{5/4}$. We show for all sufficiently large $N$ that there is a set $T\subseteq V$ of size at most $2N^{7/8}$ with the following property.

> At least $N/16$ distinct nonzero rows $a$ occur on a pair in $T^2$ sharing a column with a pair in $T^2$ in a different row.

Discard columns of size less than $\sqrt N$. At most $N^{7/4}$ pairs are discarded, leaving at least $N^2/8$ incorrect pairs for large $N$. Since each row contains $N$ pairs in total, at least $N/16$ rows each contain at least $N/16$ of these remaining pairs. Indeed, fewer such rows would contribute less than $N^2/16$ and the others at most $N^2/16$.

Retain vertices independently with probability $p=N^{-1/8}$. In each of these rows there are at least $N/32$ vertex-disjoint incorrect pairs in large columns, by keeping one orientation of each unordered pair. This uses that $x\mapsto x-a$ is a fixed-point-free involution for $a\ne0$. The probability of missing all these pairs in a specified row is at most $\exp(-p^2N/32)$.

For each remaining incorrect pair, at least half of its column belongs to rows other than its own. Indeed, its row is different from the selected most frequent row. Among those at least $\sqrt N/2$ alternative pairs we can greedily select at least $\sqrt N/8$ vertex-disjoint pairs. In a fixed column each vertex occurs at most once in each position by injectivity of $f$, so one selection eliminates at most four ordered pairs. No loops occur here because the column is nonzero. The probability of missing all the alternatives for a specified pair is at most $\exp(-p^2\sqrt N/8)$.

The sum of these error bounds over at most $N$ rows and $N^2$ pairs tends to zero. With probability at least $1/2$ the sample has size at most $2Np$, by Markov's inequality. Hence a sample with all the desired properties exists. This argument concerns a fixed labeling and uses no randomness from the graph $X$.

## 4. Counting the restrictions

Fix $H,T$ and an injection $g:T\to H$. On $V\setminus\{0\}$ join distinct rows when some ordered pairs of distinct points of $T$ have those rows and the same host difference under $g$. Let $J$ count the vertices incident to at least one edge in this auxiliary graph.

If $g$ induces the required adjacencies in any Cayley graph of $H$, then $\xi_a$ must be constant on each component. Indeed a host difference cannot be simultaneously present and absent from its connection set. We use only this necessary condition and need not count the connection sets. There are at most $N-1-J/2$ components including singletons. The probability of compatibility is therefore at most $2^{-J/2}$.

If (1) fails, $m\le N^{5/4}$, and Section 2 forces the failure of prediction in Section 3. Thus any violating embedding has some restriction with $J\ge N/16$. For each such restriction the probability just bounded is at most $2^{-N/32}$.

For each $m$ there are at most $m$ isomorphism types of abelian groups of that order. Indeed by the finite abelian group classification the number is the product of the partition numbers of the prime exponents $e$, and each partition number is at most the number $2^{e-1}$ of compositions of $e\ge1$. Fix one representative per type. The total number of choices to test is at most
$$
       \sum_{m\le N^{5/4}} m
       \sum_{j\le 2N^{7/8}}\binom Nj m^j
               =2^{O(N^{7/8}\log N)}=2^{o(N)}.
$$
The union bound excludes all violating hosts except with probability $2^{-N/32+o(N)}$. In particular, allowing the sample to depend on the embedding causes no problem.

The graph $X$ is itself a Cayley graph on $V$ and therefore $\eta(X)=N$. Disconnection would put the support of the connection set inside some linear hyperplane. There are $N-1$ hyperplanes, and for each the $N/2$ bits outside must all vanish. This costs at most $(N-1)2^{-N/2}$ in probability. Finally, every cyclic group has $h\le2$. This proves the theorem.

## 5. All sufficiently large orders

For each large $n$, take the largest power of two $N\le n$ and a connected witness on $N$ vertices. If $n>N$, form a Cayley graph on $V\times\mathbb Z/2\mathbb Z$ with the old generators in layer zero and every element of layer one as an extra generator. Keep layer zero and any $n-N$ vertices from layer one. The resulting graph is connected, has $\eta\le2N$, and every cyclic host contains the original induced witness. For $n=N$ simply use that witness. Hence for **every** sufficiently large $n$ some connected $n$-vertex graph has $\eta_{\rm cyc}/\eta\gg n^{1/4}$.
