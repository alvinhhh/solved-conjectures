# State lower bounds for binomial equivalence of order at least three

Let $\Sigma=\{0,1,\ldots,q-1\}$ with its usual order. Write $\binom{w}{u}$ for the number of ways to read $u$ along a strictly increasing sequence of positions of $w$. Two words are **$k$-binomially equivalent** if these counts agree for every $u$ of length at most $k$. Write $S_k$ for the words whose equivalence class consists of a single word, and $\mathrm{LL}_k$ for the lexicographically least words in their classes. Letter counts fix the length and multiplicities within each class.

Let $N_L(n)$ be the least number of states of an NFA that agrees with $L$ on **every** word of length $n$, with its behavior at other lengths unrestricted. We also consider graphs with layers $0,\ldots,n$, initial vertices in layer $0$, final vertices in layer $n$, and edges reading one letter between successive layers. Let $W_L(n)$ be the least possible maximum layer size among such graphs accepting exactly $L\cap\Sigma^n$. Unfolding an NFA by input length gives $W_L(n)\le N_L(n)$. One can first absorb $\varepsilon$-moves into the initial set and the transition relations by taking closures, without adding states.

**Theorem 1.** Fix $k\ge3$ and $q\ge2$. Suppose $S_k\subseteq L$ over the full alphabet and $G(n)=|L\cap\Sigma^n|$ grows at most polynomially. Then

$$
N_L(n)\ \ge\ W_L(n)
\ =\ \Omega_{k,q,L}\left(
\left(\frac{n^{2k-3}}{(\log n)^{k(k-1)/2}}\right)^{q-1}
\right).
$$

This includes $S_k$ itself and every language choosing exactly one representative from each class, in particular $\mathrm{LL}_k$. Indeed every such choice contains all singletons, and the number of classes at length $n$ is at most

$$
\prod_{h=1}^k\left(1+\binom{n}{h}\right)^{q^h},
$$

by counting the possible values of each pattern count separately.

**Theorem 2.** For $q\ge2$ and each of $L=S_3$ and $L=\mathrm{LL}_3$,

$$
N_L(n)\ \ge\ W_L(n)\ =\ \Omega(n^3).
$$

This removes the logarithmic loss in Theorem 1 for these two binary languages at order three. For larger alphabets both bounds hold. The second proof needs only the inclusion of binary singletons and the exclusion of binary words with a smaller equivalent word, both at order three. An arbitrary choice of representatives need not satisfy the exclusion.

The first proof divides a random singleton into blocks and bounds their average entropy from below. A narrow graph would allow segments of accepting paths to be recombined into too many distinct accepted words. The second proof distinguishes many prefixes at one common cut by constructing smaller equivalent words for particular concatenations. Both bounds transfer to truncated residuals and to deterministic automaticity in the last section. All logarithms are natural.

## 1. Rounded ranks determine singleton words

In a binary word with $N$ zeros and $R$ ones, let $p_i$ be the number of zeros preceding the $i$-th one, $1\le i\le R$. We call this its **zero rank**. The vector $0\le p_1\le\cdots\le p_R\le N$ determines the word, since the $i$-th one occupies position $p_i+i$.

**Lemma 3.** Put $d=k-2\ge1$. If a real polynomial $F$ of degree at most $d$ satisfies $|p_i-F(i)|<1/2$ for every $i$, the word belongs to $S_k$.

**Proof.** The counts of $01$ and $001$ are $\sum_i p_i$ and $\sum_i\binom{p_i}{2}$, so they fix $\sum_i p_i^2$. For $0\le h\le d$ the count

$$
\binom{w}{0\,1^{h+1}}=\sum_{i=1}^R p_i\binom{R-i}{h}
$$

is obtained by fixing the first selected one. The weights, as polynomials in $i$, have respective degrees $0,\ldots,d$ and nonzero leading coefficients. Hence equivalence fixes $\sum_i p_i F(i)$, and therefore fixes $\sum_i(p_i-F(i))^2$. Each $p_i$ is the unique closest integer to $F(i)$. Changing any coordinate strictly increases the sum of squares, so no other rank vector is possible. The argument also works after translating the index origin. $\square$

[Angal et al., *Deck Reconstruction for Restricted Word Classes*, arXiv:2610.41110, Theorem 1.2 and §3.2](https://arxiv.org/pdf/2610.41110v1#page=7) prove a reconstruction threshold of at most $d+2$ for binary words with exact polynomial support. In their setting the positions of the ones are the image of consecutive indices under a monotone polynomial of degree $d$, and the competitor is unrestricted. Their proof uses the squared norm and polynomial moments. Lemma 3 adapts this argument to strict nearest-integer rounding. For $d\ge1$, passing between positions and ranks just adds or subtracts the index. After rounding, the positions need no longer agree with a polynomial of degree at most $d$.

## 2. Entropy at fixed cuts

Cut the $n$ positions into $r$ consecutive nonempty blocks of prescribed lengths. Let $X_1,\ldots,X_r$ be their labels under any distribution supported on $L\cap\Sigma^n$. If an exact layered graph has width $S$, then

$$
\sum_{b=1}^r \mathcal H(X_b)
\ \le\ \log G(n)+(r-1)\log S.
\tag{1}
$$

Here $\mathcal H(X)=-\sum_{x:p_x>0}p_x\log p_x$ with $p_x=\Pr\{X=x\}$ denotes Shannon entropy, and conditional entropy averages the entropies of the conditional laws. We use the chain rule, obtained by factoring joint probabilities into conditional probabilities. Concavity of entropy implies that conditioning reduces entropy on average and that the uniform law maximizes entropy on a finite set.

To prove (1), choose one accepting path for each word in the support. Let $V_b$ be its segment in block $b$, including both endpoints, and $Q_b$ its vertex just after block $b$. Construct a new path by drawing $V'_1$ with the law of $V_1$. Given the segments already drawn, draw $V'_b$ from the original conditional law of $V_b$ given $Q_{b-1}$ equal to the current vertex. Inductively the current vertex has the original marginal law, so the new segment also has its original marginal law. States of probability zero are never used. The segments join and the path ends at a final vertex.

Write $Y_b$ for the label of the new segment $V'_b$. The first has the law of $X_1$, and for $b\ge2$,

$$
\begin{aligned}
\mathcal H(Y_b\mid Y_1,\ldots,Y_{b-1})
&\ge \mathcal H(Y_b\mid V'_1,\ldots,V'_{b-1})\\
&=\mathcal H(X_b\mid Q_{b-1})\\
&\ge \mathcal H(X_b)-\log S.
\end{aligned}
$$

The equality uses the sampling rule and the preserved vertex marginal. The last inequality follows from $\mathcal H(X_b\mid Q_{b-1})\ge\mathcal H(X_b)-\mathcal H(Q_{b-1})$ and the width bound. The chain rule and $\mathcal H(Y_1,\ldots,Y_r)\le\log G(n)$ give (1). This upper bound concerns the output word. Several recombined paths may have the same output.

## 3. Independent streams of zero ranks

The zero ranks give all nonzero letters a common coordinate system. Each letter can have an independent polynomial, while the order within a rank can be recovered using only counts of pairs.

Write $d=k-2$, $p=q-1$ and $\eta=1/(10d^2)$. For each letter $j=1,\ldots,p$ draw an independent copy $f_j$ of the random polynomial

$$
f(x)=\beta+\alpha x+\sum_{h=2}^d c_h n(x/n)^h,
$$

with independent coefficients uniform on $\beta\in[0,1)$, $\alpha\in[2,3)$ and $c_h\in[0,\eta]$. For $d=1$ the sum is empty. On $[-n,n]$ the nonlinear part of the derivative has modulus at most $\eta\sum_{h=2}^d h\le1/10$, so

$$
1.9\le f'(x)\le3.1.
\tag{2}
$$

For stream $j$ use ranks $u_{j,i}=\lfloor f_j(i)\rfloor$, $1\le i\le n$. They strictly increase, with successive differences between $1$ and $4$. The first rank is between $2$ and $4$, and $u_{j,n}\ge n$. Thus every four consecutive ranks in $[1,n]$ include a rank of the stream. Indeed before the first there are at most three missing ranks, and between successive candidates there are at most three, including when the next candidate lies beyond $n$.

Form $n$ groups, numbered $1,\ldots,n$. Group $v$ consists of one zero followed, in increasing order, by all letters $j$ having $u_{j,i}=v$ for some $i$. Keep the first $n$ letters of the concatenation. Each stream retains an initial segment of its occurrences, even if the cut falls inside a group. Every retained occurrence has exactly its prescribed number of preceding zeros.

Almost surely no $f_j(i)$ is integral, by the independent continuous intercepts and the finite number of tests. In the projection deleting all letters except $0,j$, we then have $|u_{j,i}-(f_j(i)-1/2)|<1/2$ for every retained index. Lemma 3 applies with $j$ playing the role of one. Any equivalent word has equivalent projections because deletion leaves all counts on the retained alphabet unchanged. Thus it has the same zero ranks for all occurrences and the same total number of zeros.

At different ranks the relative order of any two nonzero occurrences is fixed. Thus for letters $0<a<b$ the contribution of pairs at different ranks to the count of $ba$ is fixed. The original word has no additional $ba$ pairs at equal ranks. Equality of this count forces the same for every competitor, for every pair of letters. Hence every group, including any partial last group, has its prescribed order. This proves that the random word belongs to $S_k$ almost surely.

### Blocks and index cells

Set

$$
r=\lceil\log n\rceil,\qquad
\ell=\left\lfloor\frac{n}{40qr}\right\rfloor.
$$

Use fixed cuts after positions $\lfloor bn/r\rfloor$ for $0\le b\le r$. We work for sufficiently large $n$ at fixed $k,q$. A block of length $L_b$ intersects at least $L_b/q$ groups since each has length at most $q$. At most two intersected groups fail to lie wholly in the block, counting a group truncated at the end of the word as incomplete. The complete groups are consecutive. Each stream therefore contributes at least

$$
\left\lfloor\frac{L_b/q-2}{4}\right\rfloor
\ \ge\ 2\ell
$$

consecutive occurrence indices, using $L_b\ge n/r-1$. Here and below a block refers to positions in the merged word.

For each stream partition the candidate indices $1,\ldots,n$ into full cells $a+1,\ldots,a+\ell$ with $a$ a multiple of $\ell$, discarding the final remainder. Any $2\ell$ consecutive indices contain a full cell, since at most $\ell-1$ indices are skipped to reach the next cell start. In each block choose the first full cell contained in its stream indices, separately for each stream. Within a stream the chosen cells are distinct. The choice depends on all streams through their merged positions.

### Fractional parts in a cell

Use the constants

$$
K=\frac{2(2d)^d}{d!},\qquad J=\lfloor dK\rfloor+1.
$$

For a full cell starting at index $a+1$, divide $(a,a+\ell]$ into $J$ equal parts, each open on the left and closed on the right. In each part $U$ take the two minima over its integer indices

$$
\min_{i\in U\cap\mathbb Z}\{f(i)\},
\qquad
\min_{i\in U\cap\mathbb Z}(1-\{f(i)\}),
$$

where braces denote fractional part. Let $Z(f,a)$ be the larger of $1$ and $\ell$ times the largest of these $2J$ minima. Assume $\ell\ge2J$, so each part contains at least $\ell/(2J)$ indices.

For a **fixed** cell and $z\ge1$,

$$
\Pr\{Z(f,a)>z\}\le \frac{4J^2}{z}.
\tag{3}
$$

Conditional on the higher coefficients, the fractional parts at two distinct indices $i,i'$ are independent uniforms. In fact $\{\beta+i\alpha\}$ is uniform even given $\alpha$, and $\{(i'-i)\alpha\}$ is uniform because $\alpha$ ranges uniformly over a unit interval. Adding the second variable to the first modulo one and translating both coordinates by fixed terms gives the assertion. For $1\le z\le\ell$, count the hits in a given part at one specified end of $[0,1)$ within distance $z/\ell$. The count has mean at least $z/(2J)$ and variance at most its mean by pairwise independence. Chebyshev's inequality bounds the probability of no hit by $2J/z$. A union bound gives (3), which is trivial for $z>\ell$.

Let $Z_b$ be the largest of the $p$ statistics on the cells chosen in block $b$. Put $T=320pqJ^2$. Then

$$
\frac1r\sum_{b=1}^r\Pr\{Z_b>z\}\le\min(1,T/z),
\qquad
\frac1r\sum_{b=1}^r\mathbb E\log Z_b\le1+\log T.
\tag{4}
$$

Indeed, for each realization, the number of blocks with $Z_b>z$ is at most the number of full cells over all streams whose statistic exceeds $z$. There are at most $pn/\ell\le80pqr$ such candidate cells for large $n$. Take expectations and use (3), then integrate the tail against $dz/z$ from $1$ to infinity. This counting step avoids conditioning (3) on selection of the cell.

## 4. What a matching block determines

Fix a reference sample $(f_1,\ldots,f_p)$ and one block $b$. Draw an independent second sample $(g_1,\ldots,g_p)$. Suppose the two block labels agree. For $0\le j\le p$ let $s_j$ be the number of letters $j$ strictly before the block in the second word minus that number in the first. The prefix lengths are equal, so

$$
|s_j|\le n,\qquad \sum_{j=0}^p s_j=0.
\tag{5}
$$

The $i$-th occurrence of $j>0$ in the first word, if in the block, matches occurrence $i+s_j$ in the second. The zeros within the block preceding these two occurrences agree, even if the block starts inside a group. Hence

$$
\lfloor g_j(i+s_j)\rfloor=\lfloor f_j(i)\rfloor+s_0.
$$

On the selected cell of stream $j$, abbreviate $f=f_j$, $g=g_j$, $s=s_j$ and $Z=Z_b$. The polynomial $P(x)=f(x)-g(x+s)+s_0$ satisfies

$$
\{f(i)\}-1<P(i)\le\{f(i)\}
\tag{6}
$$

at every integer index in the cell.

### Interpolation and extrapolation

Put $R(t)=P(a+\ell t)$ and $M=\max_{0\le t\le1}|R(t)|$. We show that

$$
M\le 2Z/\ell,\qquad
|P(0)|\le K\,\frac Z\ell\left(\frac n\ell\right)^d,\qquad
|[t^h]R|\le 2^d K\,\frac Z\ell\quad(0\le h\le d).
\tag{7}
$$

Interpolate $R$ at the nodes $v/d$, $0\le v\le d$. The absolute denominators of the Lagrange basis polynomials are $v!(d-v)!/d^d$, with sum of reciprocals $(2d)^d/d!=K/2$. On $[0,1]$ each numerator is a product of $d$ linear factors of modulus at most one, so its derivative has modulus at most $d$. Thus $\max|R'|\le dKM/2$ there.

If $M>0$, choose a part of the normalized partition whose closure contains a point of maximum modulus. Since $J>dK$, the oscillation on its closure is less than $M/2$. Throughout the part $R$ has constant sign and modulus at least $M/2$. For positive sign apply (6) at an index minimizing $\{f(i)\}$ in that part. For negative sign use an index minimizing $1-\{f(i)\}$. In either case $M/2\le Z/\ell$. The same bound holds for $M=0$.

At $t=-a/\ell$ every numerator factor has modulus at most $(a+\ell)/\ell\le n/\ell$. Also the sum of absolute coefficients of each numerator is at most $2^d$, by multiplying the corresponding bounds for the factors. Applying the interpolation formula with the bound on $M$ proves the other two inequalities of (7).

### Removing the unknown offsets

Call the reference block good if

$$
Z_b\le z_*=\frac{\ell}{2K}\left(\frac{\ell}{n}\right)^d.
$$

Then (7) gives, simultaneously for all $j>0$,

$$
|g_j(s_j)-f_j(0)-s_0|\le 1/2.
\tag{8}
$$

If $s_0\ge0$ and some $s_j\le-1$, (2) and $|g_j(0)-f_j(0)|<1$ give $g_j(s_j)-f_j(0)-s_0<-0.9$. If $s_0\le0$ and some $s_j\ge1$, the same expression exceeds $0.9$. Both contradict (8). Thus all offsets are nonnegative when $s_0\ge0$ and nonpositive when $s_0\le0$. By (5) they all vanish. In particular, estimating a good block's probability requires just one set of coefficient constraints, with no summation over possible offsets.

### Volume in coefficient space

Write $D=d(d+1)/2$ and $E=D+d+1=(d+1)(d+2)/2$. For a given stream use the basis $(x/n)^h$, $0\le h\le d$. The coefficient vector of $g$ is $(\beta,n\alpha,nc_2,\ldots,nc_d)$ with density $\eta^{1-d}n^{-d}$ on its box. Substitution $x=a+\ell t$ gives the local coefficient of $t^h$ as

$$
\left(\frac{\ell}{n}\right)^h
\sum_{v=h}^d \binom{v}{h} (a/n)^{v-h} b_v,
$$

where $b_v$ are the original coefficients. This triangular map has determinant $(\ell/n)^D$. For a good block the offsets vanish, so the last bound of (7) confines the local coefficients of $g$ to a box centered at those of $f$, of side $2^{d+1}KZ_b/\ell$ in each coordinate.

Let $X_b$ denote the label of block $b$ in the random word and $\pi_b(x)=\Pr\{X_b=x\}$. For a good reference block with label $x$, matching it requires the second sample to lie inside all $p$ boxes. Their centers, locations of the cells and common size bound are fixed by the reference sample. The second sample may select different cells. Its coefficient vectors are independent, so

$$
\begin{aligned}
\pi_b(x)
&\le \left[
\eta^{1-d}n^{-d}\left(\frac n\ell\right)^D
\left(\frac{2^{d+1}K Z_b}{\ell}\right)^{d+1}
\right]^p\\
&\le \left[C_0\,n^{-(2d+1)}r^E Z_b^{d+1}\right]^p.
\end{aligned}
\tag{9}
$$

Here $n/\ell\le80qr$ and $C_0=\eta^{1-d}(2^{d+1}K)^{d+1}(80q)^E$. The two powers contributing to $2d+1$ come from the density in $d$ nonconstant coefficients and the precision in all $d+1$ local coefficients.

## 5. Proof of Theorem 1

Put $A=(2d+1)\log n-E\log r$. On good blocks (9) gives

$$
-\log\pi_b(X_b)\ge p\bigl(A-\log C_0-(d+1)\log Z_b\bigr).
$$

On the remaining blocks the left side is nonnegative. The observed label has positive mass almost surely, since the set of possible labels is finite. For large $n$ we have $A>0$ and $z_*\ge1$. Taking expectations, dropping the positive term $A$ on bad blocks and using (4) gives

$$
\frac1r\sum_b\mathcal H(X_b)
\ge p\left(A-\log C_0-(d+1)(1+\log T)-\frac{AT}{z_*}\right).
\tag{10}
$$

Since $z_*\ge n/(2K(80qr)^{d+1})$, the last term in parentheses tends to zero. In particular the right side is at least $p(A-C_1)$ for large $n$, where $C_1=\log C_0+(d+1)(1+\log T)+1$.

Suppose $G(n)\le C_L n^\gamma$ eventually, with $C_L\ge1$ and $\gamma\ge0$. Applying (1), using $A\ge C_1$ eventually and $r-1\ge(\log n)/2$, yields

$$
\log W_L(n)\ge
\frac{rp(A-C_1)-\log G(n)}{r-1}
\ge p(A-C_1)-2\gamma-\log C_L.
$$

As $r\le2\log n$ for large $n$, an admissible multiplicative constant in Theorem 1 is $2^{-pE}\exp(-pC_1-2\gamma)/C_L$. Finally $2d+1=2k-3$ and $E=k(k-1)/2$. $\square$

**Counting words.** The construction and (3)–(10) also work with one block, $r=1$ and $\ell=\lfloor n/(40q)\rfloor$. Bounding the resulting word entropy by $\log|S_k\cap\Sigma^n|$ gives

$$
|S_k\cap\Sigma^n|=\Omega_{k,q}\left(n^{(2k-3)(q-1)}\right).
$$

For $q=2$, $k=3$, the ones in this construction occupy the positions $\lfloor(\alpha+1)i+\beta\rfloor$ lying in $[1,n]$. These words are balanced. Indeed the number of ones in positions $a+1,\ldots,a+h$ counts the integers in

$$
\left[\frac{a+1-\beta}{\alpha+1},\frac{a+h+1-\beta}{\alpha+1}\right).
$$

This interval has length $h/(\alpha+1)$ independent of $a$, so counts in equal-length factors differ by at most one. The cubic scale for counting balanced binary words is classical. The Lipatov–Mignosi formula for their total number is

$$
1+\sum_{v=1}^n(n-v+1)\varphi(v),
$$

where $\varphi$ is Euler's totient function. See [Elizalde and Galván, Theorem 14](https://www.mat.univie.ac.at/~slc/wpapers/FPSAC2024/68.pdf#page=7) and the [historical attribution in *The number of binary rotation words*](https://www.cambridge.org/core/journals/rairo-theoretical-informatics-and-applications/article/abs/number-of-binary-rotation-words/1B4EA51988BD1357DF969BA47A19B69C). Counting words alone does not give a cubic state bound. With one block the coefficient of $\log S$ in (1) vanishes.

## 6. A cubic bound at a single cut

We prove Theorem 2 using only the letters $0<1$. No equivalent word can introduce any other letter, by equality of letter counts. Throughout this section one may take any $L$ satisfying

$$
S_3\cap\{0,1\}^*\ \subseteq\ L\cap\{0,1\}^*
\ \subseteq\ \mathrm{LL}_3\cap\{0,1\}^* .
$$

### Three moments

Index the $R=2M+1$ ones by $i=-M,\ldots,M$ and write $P_i$ for their zero ranks. With $N$ zeros and $R$ ones fixed, the three quantities

$$
\sum_i P_i,\qquad \sum_i iP_i,\qquad \sum_i P_i^2
\tag{11}
$$

determine the order-three class exactly. Necessity follows from $01$, $001$ and $011$, the last having count $\sum_i(M-i)P_i$. For sufficiency, the counts of $010$, $100$ and $110$ are respectively

$$
\sum_i P_i(N-P_i),\qquad
\sum_i\binom{N-P_i}{2},\qquad
\sum_i(i+M)(N-P_i).
$$

These too follow from (11). The counts of $011,101,110$ sum to $N\binom{R}{2}$, and the count of $10$ is $NR$ minus that of $01$. Pure powers are fixed by multiplicities.

### The diagonal words

Take integers $B\ge4$, $M=8B$, $N\ge8M+2$, and put $U=4M+1$. Use all parameters $A=(\alpha_A,\beta_A)$ of the form

$$
\alpha_A=3+u/h,\qquad \beta_A=v/h,\qquad
1\le u<h\le B,\quad \gcd(u,h)=1,\quad
0\le v<h,\quad v\ \text{even}.
$$

Define the word $w_A$ by

$$
P_i^A=U+\lfloor\alpha_A i+\beta_A\rfloor,\qquad -M\le i\le M.
$$

The ranks lie between $U-4M=1$ and $U+4M\le N-1$, and successive differences are $3$ or $4$. Since the fractional parts are multiples of $1/h$, each rank differs from

$$
U+\alpha_A i+\beta_A-\frac12+\frac1{2h}
$$

by at most $1/2-1/(2h)$. Lemma 3 makes $w_A$ a singleton, so $w_A\in L$.

Split $w_A=x_A y_A$ immediately after the one indexed by $0$. Its rank is $U$ for every parameter, so $|x_A|=U+M+1$ and $|y_A|=N-U+M$. The mixed word $x_A y_{A'}$ has ranks $P_i=P_i^A$ for $i\le0$ and $P_i=P_i^{A'}$ for $i\ge1$. There is no shift because all prefixes have $U$ zeros and $M+1$ ones. The join also has gap at least three, since $P_0^A=P_0^{A'}$.

### Rejecting one direction of each pair

Order the parameters lexicographically by slope and then phase. We claim that $A>A'$ implies $x_A y_{A'}\notin L$. It suffices to find indices $-M\le i<i+e<j<j+e\le M$ with

$$
(P_{i+e}-P_i)-(P_{j+e}-P_j)=2.
\tag{12}
$$

Indeed change these four ranks by $(+1,-1,-1,+1)$ in that order. The original ranks lie in $[1,N-1]$, and each gap decreases by at most two from a value of at least three. The new ranks therefore lie in $[0,N]$ and remain strictly increasing. The sum is unchanged, as is the weighted sum since $i-(i+e)-j+(j+e)=0$. The change in the sum of squares is

$$
4+2(P_i-P_{i+e}-P_j+P_{j+e})=0.
$$

Thus (11) gives an equivalent word. At the first altered one this word has a zero instead, so it is lexicographically smaller. The mixed word is excluded.

For a reduced slope $3+u/h$ and a phase $v/h$, every $h$ consecutive starting indices realize all fractions $0,1/h,\ldots,(h-1)/h$. Therefore the increments over a fixed length $e$ attain both $\lfloor e\alpha\rfloor$ and $\lceil e\alpha\rceil$ among these starts, including the case where the two values agree.

**Different slopes.** Let $a,b$ be the respective denominators of $\alpha_A>\alpha_{A'}$. Choose an integer $D_0\in(a,a+b]$ with $\{D_0\alpha_{A'}\}=1-1/b$, possible by coprimality. Since $\alpha_A-\alpha_{A'}\ge1/(ab)$, we have $D_0(\alpha_A-\alpha_{A'})>1/b$. Thus $D_0\alpha_A>\lfloor D_0\alpha_{A'}\rfloor+1$, so the function

$$
F(e)=\lceil e\alpha_A\rceil-\lfloor e\alpha_{A'}\rfloor
$$

satisfies $F(D_0)\ge2$. It starts at zero and changes by at most one per step, since both terms increase by three or four. Choose $1\le e\le D_0\le2B$ with $F(e)=2$. Take $i$ in $[-M,-M+a-1]$ attaining the ceiling increment on the left and $j$ in $[1,b]$ attaining the floor increment on the right. Then $i+e\le-5B-1<0$ and $j+e\le3B\le M$, proving (12).

**Equal slopes.** Let $\alpha$ have denominator $h$ and put $\delta=\beta_A-\beta_{A'}$. The even phase numerators give $2/h\le\delta<1$. Choose $h<e\le2h$ with $\{e\alpha\}=1/h$, and $1-h\le j\le0$ with $\{j\alpha+\beta_A\}=0$. The interval from $j$ to $j+e$ crosses the cut, with $1\le j+e\le2h\le M$. Its increment is

$$
P_{j+e}-P_j=\lfloor e\alpha-\delta\rfloor
=\lfloor e\alpha\rfloor-1,
$$

because $-1<1/h-\delta<0$. Choose $i$ in $[-M,-M+h-1]$ attaining the left increment $\lceil e\alpha\rceil=\lfloor e\alpha\rfloor+1$. Now $i+e\le-5B-1<j$, giving (12) again.

### Counting and separating the paths

Among ordered pairs in $[1,B]^2$ at least $B^2/4$ are coprime. Indeed the fraction with a common divisor greater than one is at most

$$
\sum_{m=2}^{\infty}m^{-2}
\le \frac14+\int_2^\infty x^{-2}\,dx=\frac34.
$$

Remove the sole coprime diagonal pair and use symmetry. This leaves at least $B^2/8-1/2$ choices with $u<h$. Discarding $h<B/4$ costs at most $B^2/32$, leaving at least $B^2/16$ choices for $B\ge4$. Each admits $\lceil h/2\rceil\ge B/8$ phases. Hence there are at least $B^3/128$ parameters.

Choose an accepting path for every $x_A y_A$. If two chosen paths meet at their common cut, interchanging the tails accepts both mixed words. One has just been excluded. Thus the cut has at least $B^3/128$ vertices. This is a triangular fooling set, with a single suffix $y_{A'}$ distinguishing $x_A$ from $x_{A'}$ whenever $A>A'$.

For every $n\ge323$ set $B=\lfloor(n-3)/80\rfloor$, $M=8B$ and $N=n-(2M+1)$. Then $B\ge4$, $N\ge8M+2$ and $B\ge n/160$. It follows that $W_L(n)\ge n^3/(128\cdot160^3)$, proving Theorem 2. $\square$

## 7. Truncated residuals and deterministic automaticity

[Lejeune, Rigo and Rosenfeld, *On the binomial equivalence classes of finite words*, §6, p. 20](https://arxiv.org/pdf/2001.11732v1#page=20) use a horizon denoted there by $C$. Write it here as $H$. For integers $0\le t\le H$, their number of distinct rows is

$$
A_L(H,t)=
\left|\left\{
\{z\in\Sigma^{\le H-t}:uz\in L\}:
u\in\Sigma^{\le t}
\right\}\right|.
$$

The extra restriction $uz\in\Sigma^{\le H}$ holds automatically. Write $D_L(H)$ for the minimum number of states of a DFA agreeing with $L$ at every length through $H$. Such a DFA distinguishes any two different rows, so $A_L(H,t)\le D_L(H)$.

Put $m=\min(t,H-t)$. We have

$$
W_L(m)\le A_L(H,t),\qquad
W_L(H)\le N_L(H)\le D_L(H).
\tag{13}
$$

For the first inequality, at layer $j$ of a graph for length $m$ identify prefixes $u$ of length exactly $j$ with the same continuation set $\{z\in\Sigma^{m-j}:uz\in L\}$. Appending a letter gives a well-defined transition to layer $j+1$, since the next continuation set is obtained by requiring that letter first. Start with the empty prefix and accept in layer $m$ exactly when the continuation set contains the empty word. Equal rows in the displayed definition of $A_L(H,t)$ imply equal continuation sets within a layer, as $j\le t$ and $m-j\le H-t$. The graph therefore has width at most $A_L(H,t)$. Only the layerwise identifications are needed. The second inequality chain follows by restricting a through-$H$ automaton to its length-$H$ behavior.

In particular, with $B_{k,q}(x)=(x^{2k-3}/(\log x)^{k(k-1)/2})^{q-1}$, Theorem 1 gives

$$
A_L(H,t)=\Omega_{k,q,L}(B_{k,q}(m)),\qquad
D_L(H)=\Omega_{k,q,L}(B_{k,q}(H)).
$$

For each of $S_3$ and $\mathrm{LL}_3$, Theorem 2 also gives

$$
A_L(H,t)=\Omega(m^3),\qquad D_L(H)=\Omega(H^3).
$$

The row bounds hold uniformly as $m\to\infty$. In the cubic construction one can also take $n=m$ directly, since then each distinguishing prefix has length at most $t$ and its distinguishing suffix has length at most $H-t$. The deterministic bounds use the full horizon $n=H$.
