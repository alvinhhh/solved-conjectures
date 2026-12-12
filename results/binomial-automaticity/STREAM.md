# State bounds from rounded positions

[Question](README.md) · [DFA minimum](../../lean/StreamMinimum.lean) · [Languages of polynomial growth](../../lean/StreamPolynomial.lean) · [Finite checks](check_stream.py)

Fix an ordered alphabet of size $q\ge2$ and an order $k\ge3$. Write
$$
d=k-2,\quad p=q-1,\quad E=\frac{(d+1)(d+2)}2,\quad D=\frac{d(d-1)}2.
$$
Let $L$ contain every word that is alone in its $k$-binomial class. Suppose the number $G_n$ of its words of length $n$ is bounded by a polynomial. For all sufficiently large $n$,
$$
\boxed{\quad S\ \ge\ c\left(\frac{n^{2d+1}}{(\log n)^E}\right)^p \quad}
$$
with a constant $c>0$ independent of $n$. Here $S$ may be any of the following.

* The number of states of an NFA or DFA agreeing with $L$ on all words of length $n$.
* The maximum number of reachable vertices in a layer of a graph recognizing the same length-$n$ slice, with one letter per edge between successive layers.
* The number of distinct rows of $L$ with prefix length at most $t$ and suffix length at most $H-t$, where $n=\min(t,H-t)$.

In particular this covers the lexicographically least representatives, the singleton language and every choice of one representative per class. There are at most $\prod_{j=1}^k(1+\binom nj)^{q^j}$ different profiles at length $n$. Agreement through length $n$ implies agreement at length $n$. [The minimum over deterministic automata](../../lean/StreamMinimum.lean) exists by the [padded construction](../../lean/RowsMachine.lean).

We prove the estimate using a finite family of words. Many choices of parameters can produce the same word. We count them all, bounding the frequency of each block label by encoding the parameters that could have produced it. This proof supplies the sample existence step for the [weighted counting argument](EXACT.md#2-weight-the-labels-at-each-cut) with its own grid and constants.

## 1. A singleton for each parameter

Choose a reference letter $z$. Index its occurrences starting at zero. For each other letter $j$, its rank at occurrence $i$ is the number of copies of $j$ strictly before that occurrence of $z$.

Choose a prime $P>n^{d+1}$. For each $j$ independently take $d+1$ integers $c_{jh}$ from $0$ through $P-1$, using all $F=P^{(d+1)p}$ arrays equally. Define
$$
B_0=B_1=1,\qquad B_h=d^2n^{h-1}\quad(2\le h\le d),
\qquad
f_j(x)=x+\frac1P\sum_{h=0}^d\left\lfloor \frac{c_{jh}}{B_h}\right\rfloor x^h,
\qquad R_j(i)=\lfloor f_j(i)\rfloor .
$$
Then $R_j(0)=0$. At integers $0\le i<n$, the increment of $x^h$ is at most $hn^{h-1}$. The contribution from all degrees at least two is at most $\sum_{h=2}^d h/d^2\le1$. The constant term cancels and the linear increment is in $[1,2)$. Hence $1\le R_j(i+1)-R_j(i)\le3$.

Write $n+1$ copies of $z$, with exactly $R_j(i+1)-R_j(i)$ copies of each $j$ between occurrences $i$ and $i+1$. Sort each gap in increasing order, with repetitions. This whole word is alone in its class.

To see this, fix $j$ and put $x_i=f_j(i)+1/(2P)$. The grid gives $R_j(i)<x_i<R_j(i)+1$. On nonnegative integers the unique minimum of
$$
e_i(b)=b^2+b-2x_i b
$$
is attained at $b=R_j(i)$, since $e_i(b+1)-e_i(b)=2(b+1-x_i)$. Sum $e_i(b_i)$ over the copies of $z$, where $b_i$ is the actual rank. The sum is determined by scattered counts of length at most $d+2$. Indeed, multiplying a pattern count by a letter count amounts to inserting a new position in one of its gaps or reusing one matching position. Thus each multiplication costs at most one in pattern length. Just before the distinguished $z$, the count of earlier copies of $z$ is $i$. The polynomial times $b_i$ therefore costs at most $d+1$, and $b_i^2$ costs at most two. Summing over the distinguished positions appends $z$ to each pattern.

Every equivalent word has the same number of copies of $z$ and attains the same total minimum. It has every prescribed rank. This argument adapts the moment method for polynomial supports of [Angal et al., Theorem 1.2 and §3.2](https://arxiv.org/pdf/2610.41110v1#page=7) to rounding. The ranks and total letter counts fix the multisets in every gap. For any $x>y$ the number of scattered $xy$ pairs crossing gaps or involving a marker is now fixed. In the constructed word no such pair lies inside a gap. Equality of the pair counts forces the other word to have no internal inversions either. All gaps agree.

Take the first $n$ symbols. A prefix of a singleton is a singleton, since appending the original suffix to an equivalent prefix preserves equivalence by splitting each pattern at the join. The extra marker ensures that even a gap cut short by truncation has length at most $3p$. Every $G=1+3p$ consecutive symbols contain a marker.

[Implementations of the moment argument](../../lean/StreamRanks.lean), [sorting](../../lean/StreamUnique.lean) and [truncation](../../lean/StreamSample.lean).

## 2. Blocks and windows

Put $r=\lfloor\log_2 n\rfloor+1$, $C_0=8G(d+1)$, $A=C_0r$ and $\ell=\lfloor2n/A\rfloor$. Use $n$ large enough that $A^{d+1}\le n$. Then $\ell\ge n/A$, hence $\ell^{d+1}\ge n^d$. Set $C=2(d+1)\ell$ and $B=2GC$. Cut at
$$
0,B,2B,\ldots,(r-1)B,n .
$$
Indeed $rB\le n$. Each of the $r$ blocks contains at least $2C$ consecutive marker indices. Among these take the entire cell of $C$ indices starting at the first multiple of $C$ **strictly greater** than the number of markers before the block. Cells cannot repeat within a sample. There are at most $n/C\le4Gr$ available cells.

For a cell $[a,a+C)$ consider the $d+1$ windows of integer indices
$$
[a+2j\ell,a+(2j+1)\ell),\qquad 0\le j\le d .
$$
The height of the block is the least integer $t\ge0$ for which, in each window and for each non-reference letter, the fractional parts of its polynomial hit both $[0,Z/\ell]$ and $[1-Z/\ell,1]$, with $Z=2^t$. The indices witnessing the two hits may differ. Such a height exists since $Z\ge\ell$ suffices.

For **fixed** indices in a fixed window, condition on the coefficients of degree at least two. At two distinct indices the two residues of $P f_j$ modulo $P$ are independent uniform residues. The affine map from $c_{j0},c_{j1}$ has determinant the difference of the indices, nonzero modulo $P$. For $Z<\ell$ either end has hit probability $b\ge Z/(2\ell)$ since even the upper end contains $\lfloor PZ/\ell\rfloor$ residues. The number $X$ of hits has mean $\ell b$ and variance $\ell b(1-b)$ by pairwise independence. Therefore the fraction with $X=0$ is at most $1/(\ell b)\le2/Z$.

Sum over the two ends, $p$ letters, $d+1$ windows and all fixed cells. For each array, distinct failing blocks map to distinct failing cells. Writing $h_b(i)$ for the height at block $b$ of array $i$, we obtain
$$
2^t\#\{(b,i):h_b(i)>t\}\le 16Gp(d+1)Fr\le F(r+1)2^u,\qquad u=16Gp(d+1).
$$
This [tail estimate](../../lean/StreamTail.lean) avoids conditioning the uniformity calculation on which cell the word selected. It implies $\sum_{b,i} h_b(i)\le(u+3)Fr$ by summing the trivial bound through $u$ and then the geometric tail.

## 3. How much information a block carries

Fix a sample and a block of height $t$, and let $Z=2^t$. Consider a second sample with polynomials $g_j$ giving the **same string** in this block. Just before the block, subtract the original prefix counts from the new counts. Write $s$ for the difference at $z$ and $t_j$ for the others. The cut lengths agree, so $s+\sum_j t_j=0$. Within the block, marker $i$ matches marker $i+s$ and their ranks differ by $t_j$. Thus
$$
Q_j(x)=f_j(x)-g_j(x+s)+t_j
\quad\text{satisfies}\quad
Q_j(i)=\{f_j(i)\}-\{g_j(i+s)\}.
$$
In every window the low hit gives $Q_j\le Z/\ell$ and the high hit gives $Q_j\ge-Z/\ell$. One value is already within that absolute bound or the two values have opposite signs. Continuity gives a real node in the window where $|Q_j|\le Z/\ell$. Nodes from different windows are separated by at least $\ell$.

**Interpolation.** Suppose a polynomial $Q$ of degree at most $h$ has absolute value at most $\epsilon$ at $h+1$ real nodes separated by at least $\ell$. Its coefficient of degree $h$ has absolute value at most $\epsilon(2/\ell)^h$. At any point within distance $M$ of every node its absolute value is at most $\epsilon(1+2M/\ell)^h$. For $h=0$ use the one value. Otherwise subtract the value at the first node $x_0$ and divide by $X-x_0$. The quotient has degree at most $h-1$ and is bounded by $2\epsilon/\ell$ at the other nodes. Its coefficient of degree $h-1$ gives the required coefficient. For the value estimate multiply back and use $1+y(1+y)^{h-1}\le(1+y)^h$ at $y=2M/\ell$.

Applying this to $Q_j$ over the cell gives $|Q_j|\le VZ/\ell$, where $V=(1+4(d+1))^d$. Over $[0,n]$ the bound is $3^dZn^d/\ell^{d+1}\le3^d Z$. If $s\ge0$, evaluate at zero, using $f_j(0)<1$ and $g_j(s)\ge s$. This gives $t_j\ge s-1-3^d Z$. If $s<0$, evaluate at $-s$, which belongs to $[0,n]$ since the matched indices are nonnegative. This gives $t_j\le s+1+3^d Z$. In either case the zero sum bounds the other side, giving
$$
|t_j|\le p(1+3^d)Z .
$$
We have at most $(TZ)^p$ possible shift vectors for $T=1+2p(1+3^d)$. The reference shift is determined by the others.

## 4. Counting the original parameters

Compare two competitors with the same shifts. In one column suppose their raw coefficients above degree $h$ agree. The difference of the two competitor polynomials has degree at most $h$. On the cell translated by $s$, its absolute value is at most $2VZ/\ell$, since both polynomials were compared to the original over the entire cell. We need no common choice of the nodes from §3. Take $h+1$ points spaced by $\ell$ in the translated cell. By interpolation their coefficients at degree $h$ differ by at most $2VZ\,2^h/\ell^{h+1}$. The common linear term cancels even when $h=1$.

Write $W=2V\,2^d$. For the two raw values $x,y$ this proves
$$
|\lfloor x/B_h\rfloor-\lfloor y/B_h\rfloor|
   \le WZP/\ell^{h+1}.
$$
In particular $|x-y|$ is strictly less than
$$
D_h=\left\lfloor WZP B_h/\ell^{h+1}\right\rfloor+B_h+1 .
$$
If both raw values have the same remainder modulo $D_h$ they coincide. Starting at degree $d$ and descending proves injectivity of the entire encoding by shifts and remainders. This step counts different raw arrays even when their rounded polynomials agree.

Since $\ell^{h+1}\le ZP$, we have $D_h\ell^{h+1}\le(W+2)ZP B_h$. Multiply over $h$ and the $p$ columns. The sums of $h+1$ and $\max(h-1,0)$ over $0\le h\le d$ are $E$ and $D$. Using $B_h\le d^2 n^{\max(h-1,0)}$ gives a bound for $m_b(i)$, the number of arrays with this same block label,
$$
\ell^{Ep} m_b(i)\ \le\ F(Kn^D)^p\,2^{(d+2)p h_b(i)},\qquad
K=T\big((W+2)d^2\big)^{d+1}.
$$
The height on the right is that of the original array. Other arrays giving the same block can have different heights. See [the coefficient estimates](../../lean/StreamCompare.lean), [the encoding](../../lean/StreamDigits.lean) and [its size](../../lean/StreamVolume.lean).

## 5. From labels to states

For each sampled word choose one accepting path. At a cut use its vertex as a color and take the set of suffixes of the remaining length that lead to acceptance from this vertex. Every such suffix completes the chosen prefix to a word of $L$, so the initial set has size at most $G_n$. The sets are nonempty, equal colors at the same cut have equal sets, and prepending the chosen block takes every suffix at the next cut into the current set. For rows, use the truncated residual as color and keep only suffixes of the remaining length. Each prefix has length at most $n\le t$ and each suffix length at most $n\le H-t$.

For completeness let $D_b(i)$ be the size of the suffix set at cut $b$. Fix a color and one suffix in that set. All its decompositions into the chosen block followed by a next-cut suffix must use the same block string, since the cuts have fixed lengths. Their weights $1/m_b(i)$ sum to at most one. Sum over the suffixes, divide by the common set size, then sum over colors. This gives
$$
\sum_i\frac{D_{b+1}(i)}{m_b(i)D_b(i)}\le S .
$$
Arithmetic–geometric mean and multiplication over all cuts give
$$
F^{Fr}\le S^{Fr}G_n^F\prod_{b,i}m_b(i).
$$
Choose $\gamma$ with $G_n\le(n+1)^\gamma\le2^{r\gamma}$ eventually. Insert the multiplicity bound and $\sum h_b(i)\le(u+3)Fr$, cancel $F^{Fr}$ and take the $Fr$-th root. Since $n\le A\ell$ and $E-D=2d+1$,
$$
n^{(2d+1)p}\le 2^\gamma S
 \left(K2^{(d+2)(u+3)}C_0^E\right)^p r^{Ep}.
$$
For $n\ge2$, $r\le 2\log n/\log 2$. This proves the asserted estimate.

To see that the size condition in §2 holds eventually, take $m=d+1$, $a=m+1$, $J=2^a a!$ and $b=\lfloor\log_2 n\rfloor$. For $b\ge\max(2a,JC_0^m)$ we have
$$
(b+1)^a\le 2^a(b+1-a)^a\le J\binom ba\le Jn.
$$
Multiplying by $C_0^m$ and using $JC_0^m\le b+1$ gives $(C_0r)^m\le n$.

## 6. Verification

The Lean namespace is `BinomialRows.Stream`. [`samples_exist`](../../lean/StreamAnswer.lean) supplies the full finite family with both least and singleton conclusions. [`higher_orders`](../../lean/StreamMinimum.lean) proves the bounds for the minimum deterministic state count and inclusive rows with a common positive constant and cutoff. [`polynomial`](../../lean/StreamPolynomial.lean) gives the NFA, reachable layer width and row conclusions for arbitrary $L$ under the stated inclusion and polynomial growth assumptions. [`shorter_shift`](../../lean/StreamConvention.lean) proves the separate identity for the alternate table convention.

The proof needs no enumeration. [Small exact checks](check_stream.py) exercise the rounded-word construction and the assumptions in the residue count. The formulas here give estimates. They do not identify the optimal exponents.
