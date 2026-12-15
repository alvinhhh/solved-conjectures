# The sharp entropy constant for binary Toeplitz products

Let $h$ be a positive integer, $L=\lg h$ and $W=\lfloor hL\rfloor$, with logarithms to base two. Use ordinary integer sums. We strengthen the [all-height construction](PROOF.md) for [Clifford, Jalsenius and Sach, Conjecture 1](https://arxiv.org/pdf/1504.00834#page=16).

**Theorem.** A deterministic algorithm polynomial in $h$ produces an $h\times W$ binary Toeplitz matrix and a set of $K$ columns with distinct subset sums, where
$$
 K\ \ge\ \frac{hL}2-h\sqrt{\frac{L}{8\pi}}-\frac h2\lg L-O(h)
 \qquad(h\to\infty).
$$
For independent fair input bits this gives at least $K$ bits of min-entropy and hence of Shannon entropy. **The leading constant $1/2$ is optimal** for each entropy and for the number of such columns. The lower-order terms in the displayed bound need not be optimal.

The key is to place circulants of several different densities on disjoint strips of one diagonal sequence. A common integer transformation separates the different powers of two. Within a single circulant, a polynomial root bound identifies the initial consecutive columns that we can keep.

## 1. Why the constant cannot exceed one half

For any binary matrix, each output coordinate $Y$ has variance at most $W/4$. Adding independent uniform noise on $[0,1)$ preserves its entropy in the sense that the differential entropy in bits of the sum is exactly the discrete entropy of $Y$. The density is constant on each unit interval at the probability of its left endpoint. The variance increases by $1/12$. The Gaussian maximum-entropy inequality and subadditivity now give an upper bound on the joint Shannon entropy of
$$
 \frac h2\lg\bigl(2\pi e(W/4+1/12)\bigr)
 = \frac{hL}{2}+O(h\lg L).
$$
The same bound applies to min-entropy. If $K$ columns have distinct subset sums, fixing all the other bits allows at most one assignment of the $K$ bits for any given output. Each output thus has probability at most $2^{-K}$. This also bounds $K$ from above.

## 2. Cyclic layers and an integer transform

Take $s\ge4$, $q=2^s$, $n=q-1$ and a generator $\alpha$ of the nonzero elements of $\mathbb F_q$. Use indices modulo $n$. Write $\psi(v)=(-1)^{\operatorname{Tr}(v)}$ for the nontrivial additive character given by the absolute trace. Set
$$
 G_{ij}=\psi(\alpha^{i-j}).
$$
Each row and column sums to $-1$. Two distinct columns have dot product $-1$, since their product runs through the character on a nonzero multiple of $\mathbb F_q^*$. Each squared norm is $q-1$. With $J$ the all-ones matrix, we obtain
$$
 G^\mathsf{T}G=qI-J,\qquad (G^\mathsf{T}-J)G=qI .
$$

For $1\le m\le M=\lfloor s/2\rfloor$ choose an $m$-dimensional binary subspace $V_m$ of $\mathbb F_q$. Define a binary circulant $P_m$ by
$$
 (P_m)_{ij}=\mathbf 1\{\operatorname{Tr}(b\alpha^{i-j})=0\text{ for all }b\in V_m\}.
$$
If $e_j$ is column $j$ of the identity, define the integer columns
$$
 D_m e_j=-\mathbf 1+\sum_{b\in V_m\setminus\{0\}} e_{j-\log_\alpha b}.
$$
Here $\mathbf1$ is the all-ones vector. Summing $\psi(b\alpha^{i-j})$ over $V_m$ gives either $2^m$ or zero, by pairing with a translate of opposite sign in the latter case. The $b=0$ summand is $+1$, supplied by $G(-\mathbf1)$. Thus
$$
 2^m P_m=G D_m,\qquad
 2^m(G^\mathsf{T}-J)P_m=qD_m.
$$

Suppose we keep columns in each layer for which the corresponding columns of $D_m$ are independent modulo two. Then **all the kept columns of the $P_m$ together have distinct subset sums**. Otherwise subtract two sums, and let $t$ be the greatest layer carrying any nonzero coefficient. Apply $2^t(G^\mathsf{T}-J)$ to this signed relation. Cancel the common nonzero integer $q$ before reducing modulo two. All lower layers disappear. Each active coefficient in layer $t$ is $\pm1$, contradicting independence there.

## 3. Which columns to keep

For $1\le a<n$ put
$$
 \lambda_m(a)=\sum_{b\in V_m} b^a,\qquad
 R_m=\#\{1\le a<n:\lambda_m(a)\ne0\}.
$$
Project $D_m e_j$ into $\mathbb F_q$ by the row $(\alpha^{-ai})_i$. The all-ones part vanishes by the geometric sum. The rest gives
$$
 \sum_{i=0}^{n-1}\alpha^{-ai}(D_m)_{ij}=\lambda_m(a)(\alpha^{-a})^j .
$$
The omitted constant row has integer sum $2^m-q$, even. For each nonzero multiplier divide the row by $\lambda_m(a)$. A nonempty binary relation on columns $0,\ldots,R_m-1$ would give a nonzero polynomial $\sum_j c_j X^j$ of degree below $R_m$ vanishing at the $R_m$ distinct points $\alpha^{-a}$. This is impossible. We may keep exactly this initial segment. The same calculation for all rows, which form a Vandermonde basis, also gives binary rank $R_m$ since extension of scalars preserves rank.

## 4. Finding many nonzero multipliers

Choose a single tuple $z_1,\ldots,z_M$ and use the span of its first $m$ entries in layer $m$. We initially allow dependencies. Consider the polynomials
$$
 F_{m,a}(z)=\sum_{\epsilon\in\{0,1\}^m}\left(\sum_{i=1}^m\epsilon_i z_i\right)^a
 \quad\text{over }\mathbb F_q.
$$
For an independent prefix the value is $\lambda_m(a)$. For a dependent prefix it is zero since every vector in that span occurs with even multiplicity.

Write $\mathrm{wt}(a)$ for the number of ones in its $s$ binary digits. Frobenius expands each power by assigning each set bit to one variable. Different assignments give different exponent tuples. Summing over $\epsilon$ kills exactly the assignments that miss at least one variable, since their multiplicity is even. Thus $F_{m,a}$ is a nonzero homogeneous polynomial of degree $a$ precisely when $\mathrm{wt}(a)\ge m$. Call such pairs eligible.

Let $a_*$ be the least integer obtained by cyclically rotating the $s$ bits of $a$. Doubling modulo $n$ rotates the digits and squares the value of $F_{m,a}$ at every field tuple. For $1\le a<n$ the rotated exponent stays in this same range. We can therefore use $F_{m,a_*}$ for each eligible pair, keeping all multiplicities.

### Choosing a tuple deterministically

Give an identically zero residual polynomial weight zero. Give a nonzero residual polynomial of total degree $d$ weight $1-d/q$. At each step fix the next variable to the field element maximizing the sum of weights over all eligible pairs. Ties are arbitrary.

For a nonzero residual let $e$ be its degree in the variables left after this step, treating the next variable as a coefficient parameter. Some degree-$e$ monomial has a nonzero coefficient polynomial of degree at most $d-e$. At least $q-(d-e)$ settings retain this monomial. The average new weight is at least
$$
 (1-(d-e)/q)(1-e/q)\ \ge\ 1-d/q.
$$
Consequently the total weight never decreases. In the end it counts nonzero evaluations. If a dependency occurred, keep the longest independent prefix and extend it to $M$ independent elements. Every changed layer previously contributed zero. We have proved
$$
 \sum_{m=1}^M R_m\ \ge\
 \sum_{\substack{1\le m\le M,\ 1\le a<n\\ \mathrm{wt}(a)\ge m}}
 (1-a_*/q). \tag{1}
$$

### Computing the weights

After fixing $b<m$ entries, a surviving monomial of the remaining variables must use all of them with disjoint sets of bits from $a_*$. If the unused bits encode $c$, its coefficient is exactly $F_{b,c}$ at the fixed prefix, by summing first over the choices of the $b$ binary coefficients. Use the constant polynomial one for exponent zero, even at input zero.

Enumerate the submasks $c$ of $a_*$ satisfying $\mathrm{wt}(a_*-c)\ge m-b$. This condition is equivalent to being able to distribute the other bits among all the remaining variables. If none gives a nonzero coefficient the residual vanishes. Otherwise its degree is $a_*$ minus the smallest successful $c$. For $b\ge m$ simply evaluate the completed polynomial.

All weights multiplied by $q$ are integers. Each loop over the field, exponents, submasks or binary prefix choices has at most $q$ iterations, with a fixed number of nested loops. Field arithmetic takes polynomial time in $s$. To build the field one may try the monic degree-$s$ binary polynomials with nonzero constant term until the powers of $X$ in the quotient visit all $q-1$ nonzero residues and return to one. This certifies every nonzero residue is a unit. Existence follows from a primitive element's minimal polynomial. The resulting construction takes polynomial time in $q$.

## 5. Counting the losses

First bound the cost of replacing each eligible contribution of one by $1-a_*/q$. For a uniform string of $s$ bits, write $U$ for its least rotation as an integer divided by $q$. We include both constant strings for this estimate.

For $r\ge1$ a window of $2^{r+1}+r$ independent bits contains $N=2^{r+1}$ possible starts of the pattern consisting of one followed by $r$ zeros. Let $Y$ count its occurrences. We have $\mathbb E Y=1$. Overlapping occurrences are incompatible, and disjoint ones are independent. Thus
$$
 \mathbb E Y^2\le1+N(N-1)/N^2<2.
$$
Cauchy–Schwarz gives $\Pr(Y>0)\ge1/2$. An occurrence lets us start a rotation with $r$ zeros. Testing disjoint windows gives, for $y=2^{-r}$,
$$
 \Pr(U\ge y)\le 2^{-\lfloor s/(2^{r+1}+r)\rfloor}
 \le 2\exp(-s y\ln(2)/3),
$$
since the window length is at most $3/y$. This also holds when the string contains no full window. Integrate the tail on the intervals $[y,2y]$. For $c=s\ln(2)/3$, each $y e^{-cy}$ is at most twice the integral of $e^{-cx}$ over $[y/2,y]$. It follows that
$$
 \mathbb E U\le 2\sum_{r\ge1}2^{-r}e^{-c2^{-r}}\le \frac{12}{s\ln 2}.
$$
Even charging every exponent in every layer therefore costs at most $Mq\mathbb E U=O(q)$.

Next count ineligible pairs. Among all $q$ strings with $M$ possible layers, the loss is $q\mathbb E[(M-X)_+]$ with $X\sim\operatorname{Bin}(s,1/2)$. The all-zero string was ineligible throughout. Excluding the all-ones string costs $M$ more. If $k=\lfloor s/2\rfloor$ and $C=\binom{2k}{k}/4^k$, the expectation at $s=2k$ is $kC/2$. Indeed, sum
$$
 (k-j)\binom{2k}{j}=k\left(\binom{2k-1}{j}-\binom{2k-1}{j-1}\right)
$$
from $j=0$ to $k-1$, with zero for the negative index. Adding a fair bit for $s=2k+1$ subtracts $(1-C)/4$. Stirling's formula gives $\sqrt{s/(8\pi)}+O(1)$ in either case. Applying (1) yields
$$
 \sum_m R_m\ \ge\ nM-q\sqrt{s/(8\pi)}-O(q). \tag{2}
$$

## 6. Putting the layers on one diagonal sequence

For sufficiently large $h$, choose
$$
 s=\left\lfloor\lg\left\lfloor h/\lceil L\rceil\right\rfloor\right\rfloor,\quad
 t=\lfloor h/n\rfloor,\quad H=tn .
$$
In particular $s=L-\lg L+O(1)$, $n<h/L$ and $0\le h-H<n$. For $h=1$ return the empty matrix. For $h\ge2$ with $s<4$ one can use the [all-height construction](PROOF.md). The integer choices use bit lengths, with $W$ equal to the bit length of $h^h$ minus one.

Number rows and columns from zero. In the first $H$ rows, place layer $m$ in an $H\times H$ square starting at column $a_m=2(m-1)H$. For $0\le i,j<H$, the entry in position $(i,a_m+j)$ is
$$
 \begin{cases}
 (P_m)_{((i-j)/t)\bmod n,\,0},& t\mid i-j,\\
 0,&\text{otherwise}.
 \end{cases}
$$
This prescribes a value for each diagonal $i-a_m-j$ in $[-H+1-a_m,H-1-a_m]$. The intervals are disjoint. Set all unprescribed diagonals to zero, and use these same diagonal values in every row. The square blocks fit since $(2M-1)H\le s h\le hL$ and the width used is integral.

For each $0\le b<t$, keep columns $a_m+b+tj$ for $0\le j<R_m$. Rows $b+ti$ for $0\le i<n$ see exactly copy $b$ of each cyclic layer. Other copies contribute zero there. Thus §2 applies to each copy separately. Extra rows cannot destroy separation. The number of retained columns is $K=t\sum_m R_m$. Since $tq=H+t$, $t\sqrt{s}=O(h)$ and $(h-H)s=O(h)$, (2) proves
$$
 K\ge Hs/2-h\sqrt{L/(8\pi)}-O(h)
   \ge hL/2-h\sqrt{L/(8\pi)}-(h/2)\lg L-O(h).
$$
All loops, including the final matrix output, take polynomial time in $h$.

## 7. Scope and verification

For unrestricted coin weighing the optimal leading constant and polynomial constructions are classical. See [Bshouty, §2](https://www.learningtheory.org/colt2009/papers/004.pdf#page=3) on Fourier methods and [Knop et al., §2.1](https://www.cs.ox.ac.uk/people/standa.zivny/publications/Knop19stacs-preprint.pdf#page=5) on Lindström and Cantor–Mills. The point here is to attain the constant under the Toeplitz constraint with the given width. The matrix is fixed before sampling the input, and we guarantee separation on selected columns. This leaves open the distinct [random partial circulant](https://mathoverflow.net/questions/176987/) and [all-coins partial circulant](https://mathoverflow.net/questions/208015/) questions. The lower bound for the streaming problem follows through the original authors' reduction. Priority is unconfirmed.

[ToeplitzSpectrum](../../lean/ToeplitzSpectrum.lean) proves `ToeplitzBits.Layers.spectral_entropy`. Its inputs include the Gram and column-sum identities for $G$, the representation of each selected column on the copy rows, distinct shift indices within each layer and copy, and the evaluation rows of §3. For a point $z=\alpha^{-a}$ use the row $z^i/\lambda_m(a)$ on the specified copy and zero elsewhere. The theorem derives binary independence, integer separation, the bound $2^{W-K}$ on every output fiber and the Shannon bound $K$ for the actual Toeplitz product. [ToeplitzGram](../../lean/ToeplitzGram.lean), [ToeplitzLayer](../../lean/ToeplitzLayer.lean) and [ToeplitzParity](../../lean/ToeplitzParity.lean) supply the transformation and parity arguments.

The field construction of these inputs, algorithm, counts, asymptotic estimates and entropy upper bound are written proofs. The [checker](check_sharp.py) exercises finite cases. The separate [original theorem](../../lean/ToeplitzAnswer.lean) proves the requested positive constant unconditionally in Lean.
