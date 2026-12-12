# A finite counting proof for higher-order binomial representatives

[Question and results](README.md) · [Higher-order bounds](HIGHER.md) · [Formal reduction](../../lean/WeightedAnswer.lean) · [Exact checks](check_weighted.py)

This is an alternative finite proof of [Theorem 1](HIGHER.md). It shares the weighted inequality of §2 with the [fully formalized construction](STREAM.md). The particular grid and constants of §§3–5 below are given in writing.

## 1. A bound at a fixed length

For words on an ordered alphabet of size $q\ge2$, count every scattered occurrence of each pattern of length at most $k$. Let $\mathrm{LL}_k$ consist of the lexicographically least word in each class of equal counts. Fix $k\ge3$ and put

$$
p=q-1,\quad d=k-2,\quad J=2d+1,\quad E=(d+1)(d+2)/2,\quad D=d(d-1)/2.
$$

At length $n>0$ let $S$ denote any of the following quantities.

* The size of an NFA or DFA agreeing with $\mathrm{LL}_k$ on every word of length $n$. Other lengths are unrestricted.
* The maximum layer size of a graph accepting exactly the length-$n$ slice, with one letter per edge between successive layers.
* The number of different sets $\{z:|z|\le H-t,\ xz\in\mathrm{LL}_k\}$ for $|x|\le t$, provided $n\le\min(t,H-t)$.

Use $r\ge1$ cuts, so $R=r+1$ blocks. Require $n+1\le 2^r$ and $\ell=\lfloor n/(40qR)\rfloor\ge2J$. Define

$$
\begin{aligned}
\gamma&=\sum_{j=1}^k j q^j,\qquad A=80qR,\\
u&=\min\{v\in\mathbb Z_{\ge0}:2^v\ge640pqJ(d+1)\},\\
C&=(d+1)2^dJ^d,\qquad U=(d+1)C,\\
T&=1+2p(1+U\lceil n^d/\ell^{d+1}\rceil),\\
K&=T(2C+1)^{d+1}(10d^2)^{d-1}.
\end{aligned}
$$

Then

$$
\boxed{n^{(2d+1)p}\le 2^\gamma S\left(K\,2^{(d+2)(u+3)}A^E\right)^p.} \tag{1}
$$

Take $r=\lceil\log_2(n+1)\rceil$. Eventually $\ell\ge2J$ and $n\ge A^{d+1}$. Since $\ell\ge n/A$, the ceiling in $T$ then equals one. Thus $S=\Omega_{q,k}((n^{2k-3}/(\log n)^{k(k-1)/2})^{q-1})$. The row conclusion uses $n=\min(t,H-t)$. The same written argument works for a language containing all singleton classes with polynomial slice size, replacing $\gamma$ by a suitable degree bound.

## 2. Weight the labels at each cut

Take $F\ge1$ indexed length-$n$ samples. Distinct indices may give identical words. Every cut has a prescribed position common to all samples. Let $x_b(i)$ be sample $i$ through block $b+1$, for $0\le b\le r$. Write $x_{b+1}(i)=x_b(i)w_b(i)$. The label multiplicity $m_b(i)$ counts **all** sample indices with block $w_b(i)$, including $i$.

At each cut give each index a color and a nonempty set of exact-length suffixes, of size $D_b(i)$. Equal colors at the same cut must have identical suffix sets. Prepending $w_b(i)$ must take the next set into the current one. Suppose at most $S$ colors occur at each of the first $r$ cuts, and $D_0(i)\le G$.

Fix a color and a suffix in its current set. All indices producing that suffix by prepending must have the same label, because the label lengths agree. For each such index there is just one possible shorter suffix. Give that contribution weight $1/m_b(i)$. The total weight of this suffix is at most one. Summing over suffixes and dividing by the common set size gives at most one per color. Thus

$$
\sum_i\frac{D_{b+1}(i)}{m_b(i)D_b(i)}\le S .
$$

Apply arithmetic–geometric mean at each cut, multiply, and cancel the intermediate sizes. Since $D_r(i)\ge1$,

$$
F^{Fr}\le S^{Fr}G^F\prod_{b<r}\prod_i m_b(i). \tag{2}
$$

For the rows, use the residual as color and take the suffixes of length $n-|x_b(i)|$ that complete the prefix to a least word. The horizon assumptions cover both lengths. A DFA uses the state reached by the prefix. For an NFA or layered graph **choose one accepting path per sample** and use the visited state or vertex as color. Here the suffixes are those accepted from that particular vertex. Equal chosen vertices need not determine all completions of the original prefixes. The chosen path supplies nonemptiness and the required prepending maps. In each case, attaching the actual initial prefix injects the first suffix set into the accepted slice. We can therefore take

$$
G=\prod_{j=1}^k(1+\tbinom nj)^{q^j}\le(n+1)^\gamma\le(2^\gamma)^r
$$

by counting the possible pattern tables. For a more general language use its own slice size.

The construction below supplies nonnegative integer heights $h_b(i)$ with

$$
\begin{aligned}
2^t\#\{(b,i):b<r,\ h_b(i)>t\}&\le F(r+1)2^u &&(t\in\mathbb Z_{\ge0}),\\
\ell^{Ep}m_b(i)&\le F(Kn^D)^p\,2^{(d+2)p h_b(i)}. \tag{3}
\end{aligned}
$$

Indeed these are the only sample estimates needed. The first $u+1$ tail levels cost at most $Fr$ each. Since $r+1\le2r$, all remaining levels together cost at most $2Fr$ by a geometric sum. Hence $\sum_{b,i} h_b(i)\le(u+3)Fr$. Multiply the second inequality over the retained blocks and indices and use (2). Cancelling $F^{Fr}$ and comparing positive $F$-th powers gives

$$
\ell^{Epr}\le G\left[S\left(Kn^D 2^{(d+2)(u+3)}\right)^p\right]^r.
$$

Take the $r$-th root, use $n\le A\ell$ and cancel $n^{Dp}$. The difference $E-D=2d+1$ gives (1).

## 3. A finite set of singleton samples

Order the letters $0,\ldots,p$. Choose a prime $P>n^{d+1}$. For each nonzero letter independently use all integer tuples defining

$$
 f(x)=2x+\frac1P\sum_{h=0}^d c_hx^h,\qquad
 0\le c_0,c_1<P,\qquad
 0\le c_h\le\left\lfloor\frac{P}{10d^2 n^{h-1}}\right\rfloor\quad (2\le h\le d).
$$

One stream has at least $P^{d+1}/((10d^2)^{d-1}n^D)$ choices, by multiplying the lower bounds for the sizes of the coefficient ranges. Index the samples by the product of all $p$ grids. Different indices can yield the same word.

The slopes on $[-n,n]$ lie in $[1.9,3.1]$ because the nonlinear terms contribute in absolute value at most $\sum_{h=2}^d h/(10d^2)\le1/10$. The zero ranks $\lfloor f(i)\rfloor$, $1\le i\le n$, begin between two and four, increase by one to four and reach at least $n$. For each rank $1,\ldots,n$ output a zero and then the letters of that rank in increasing order. Keep the first $n$ symbols. The retained occurrences of each letter form an initial segment of its stream.

These words are singletons. In the projection onto zero and any one other letter, call that letter $1$ and write $v_i$ for the number of preceding zeros at occurrence $i$ of $1$. The projection is determined by the ranks and total counts. For $m$ occurrences, the patterns $01,001$ determine $\sum v_i^2$, and the counts of $0\,1^{h+1}$ give $\sum_i v_i\binom{m-i}h$ for $0\le h\le d$. The weights span polynomials in $i$ of degree at most $d$ by their distinct degrees. Consequently the counts fix

$$
 \sum_i\left(v_i-f(i)+\tfrac12-\tfrac1{2P}\right)^2.
$$

The grid spacing makes $\lfloor f(i)\rfloor$ the unique nearest integer to $f(i)-1/2+1/(2P)$, even when $f(i)$ is integral. Any change increases this sum. This is the [rounded-rank argument](HIGHER.md#1-rounded-ranks-determine-singleton-words) based on [Angal et al., Theorem 1.2 and §3.2](https://arxiv.org/pdf/2610.41110v1#page=7). With each projection fixed, occurrences of two nonzero letters at different ranks have a prescribed relative order. Their reversed-pair count is already exhausted by these pairs, forcing increasing order within every rank. This also handles a truncated last group.

## 4. Exceptional cells and the joint tail

Cut at positions $\lfloor bn/R\rfloor$ for $b=1,\ldots,R-1$. A group is one zero followed by the letters of its rank. Each block meets at least $(n/R-1)/q$ groups, at most two incomplete. Any four consecutive complete groups contain each nonzero letter. Thus the block contains at least $\lfloor((n/R-1)/q-2)/4\rfloor\ge2\ell$ consecutive indices in every stream. In each stream partition $1,\ldots,n$ into full cells $a+1,\ldots,a+\ell$ with $\ell\mid a$, omitting any final remainder. Select the first cell wholly contained in the block in each stream. A given cell is selected at most once per sample.

For each cell use $d+1$ windows

$$
 a+2j\ell/J<i\le a+(2j+1)\ell/J,\qquad 0\le j\le d.
$$

Each has at least $\ell/(2J)$ indices. Define the cell's height as the least nonnegative integer $t$ such that every window contains both a hit $\{f(i)\}\le2^t/\ell$ and a hit $1-\{f(i)\}\le2^t/\ell$. The two hits may use different indices. Take $h_b(i)$ in (3) to be the largest selected height in sample $i$ in the block following cut $b$, numbering the cuts from zero.

For a **fixed** cell put $Z=2^t<\ell$. Fix all coefficients except $c_0,c_1$. The residues of $Pf(i)$ at any two distinct indices form a uniform pair modulo $P$ because the affine map has determinant the nonzero difference of the indices modulo $P$. Either end test succeeds with probability at least $Z/(2\ell)$ since $\lfloor PZ/\ell\rfloor\ge PZ/(2\ell)$. Within one window the number of successes has mean $\mu\ge Z/(4J)$ and variance at most $\mu$ by pairwise independence. Every zero contributes $\mu^2$ to the squared deviation, so the fraction with no success is at most $4J/Z$. Summing over both ends and all windows bounds the exceptional fraction by $8J(d+1)/Z$. For $Z\ge\ell$ it is zero.

Within each sample, charge each exceptional block to a different exceptional cell. There are at most $pn/\ell\le80pqR$ fixed cells over all streams. Summing over them proves the first part of (3), without conditioning on an adaptively selected cell.

## 5. Matching one block

Fix a sample, a retained block and its height $t$. Put $Z=2^t$. For a second index with this block label let $s_j$ be the change in the count of letter $j$ before the block. Then $|s_j|\le n$ and $\sum_j s_j=0$. For a nonzero letter with original and competing polynomials $f,g$, index $i$ in the original selected cell matches $i+s_j$ in the competitor. The zero ranks differ by $s_0$. Thus for $Q(x)=f(x)-g(x+s_j)+s_0$,

$$
\{f(i)\}-1<Q(i)\le\{f(i)\}.
$$

Every coefficient of $Q(a+\ell v)$ has absolute value at most $CZ/\ell$. To see this, choose a node $(i-a)/\ell$ in each window. The $d+1$ nodes are positive, at most one and separated by at least $1/J$. The coefficient of $v^h$ in the Lagrange basis polynomial for window $j$ has sign $(-1)^{j+h}$ and magnitude at most $2^dJ^d$, by expanding the numerator and bounding each denominator factor. To bound a coefficient above, use a low hit where the sign is positive and a high hit where it is negative. For a lower bound switch the choices. The signs and size estimates hold for either choice, so adding the contributions gives the claim.

Evaluation at $v=-a/\ell$ gives $|g(s_j)-f(0)-s_0|\le U Z n^d/\ell^{d+1}=:L$. When $s_0\ge0$, every negative shift has magnitude at most $1+L$ by the slope bound and $f(0),g(0)\in[0,1)$. Their sum in magnitude bounds every positive shift. For $s_0\le0$ reverse the signs. Hence $|s_j|\le p(1+L)$. The nonzero letters determine $s_0$, so at most $(TZ)^p$ shift tuples are possible.

For fixed shifts choose the coefficients of $g$ from high degree down. With all higher coefficients fixed, a unit increase of $c_h$ changes the coefficient of $v^h$ in $Q(a+\ell v)$ by $-\ell^h/P$, independently of lower coefficients. The number of possible values is at most

$$
1+2CZP/\ell^{h+1}\le (2C+1)ZP/\ell^{h+1},
$$

since $ZP\ge\ell^{h+1}$. Multiply these estimates and divide by the lower bound on the grid size in section 3. Taking the product across streams and including the shift tuples gives the second inequality of (3).

## 6. Formal scope and reproduction

[WeightedAnswer](../../lean/WeightedAnswer.lean) uses `Samples` for common cut lengths, least representatives, the length assumptions and (3). Its prefix argument called `p` is the function $x_b(i)$ above. The alphabet contributes the separate exponent $q-1$. [WeightedRows](../../lean/WeightedRows.lean), [WeightedMachine](../../lean/WeightedMachine.lean), [WeightedRun](../../lean/WeightedRun.lean) and [WeightedAccept](../../lean/WeightedAccept.lean) prove the path bound for the three formal endpoints. [WeightedEstimate](../../lean/WeightedEstimate.lean) turns it into (1). [StreamAnswer](../../lean/StreamAnswer.lean) constructs samples with the same exponents using a different grid. The extension to languages of polynomial growth, the layered graph result and the asymptotic passage are proved in the [corresponding formalization](../../lean/StreamPolynomial.lean).

Run `lake env python3 -B check.py StreamPolynomial` in the repository's `lean` directory. The checks use Lean 4.35.0, kernel replay and an audit allowing only `propext`, `Classical.choice` and `Quot.sound`. Run `python3 check_weighted.py` beside this file for finite pattern, suffix, multiplicity, height and degree checks. The script uses small word slices and synthetic height and degree data. It checks residuals and a deterministic completion machine. The polynomial grid, singleton and interpolation proofs, the control of exceptional cells and shifts, and arbitrary nondeterministic paths are outside these tests.
