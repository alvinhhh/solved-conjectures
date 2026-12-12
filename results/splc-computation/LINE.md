# A directed search for prices

[Question](README.md) · [Market proof](PROOF.md) · [Finite certificates](FINITE.md) · [Lean composition](../../lean/LineAnswer.lean) · [Boolean circuits](check_line.py)

The search has three stages. Given a threshold game, construct a market. Given that market, construct predecessor and successor functions on fixed-length words. From **any** solution of this directed problem, recover both an accepted market report and a game solution. No step in the reduction has to follow the path from its start.

| Statement | Lean entry point |
| --- | --- |
| Every binary market request produces a directed instance. Every answer decodes correctly. | [`Binary.directed`](../../lean/LineInterface.lean) |
| The vertex length and every accepted report length have explicit polynomial bounds. | [`Binary.sizes`](../../lean/LineCost.lean) |
| The sparse and fixed-error constructions produce legal markets. Every accepted report yields a solution in four bits per original vertex. | [`Wire.sparse_reduces` and `Wire.fixed_reduces`](../../lean/LineReduce.lean) |
| The two reductions compose, including the answer map. | [`Wire.compose` and `Wire.both`](../../lean/LineAnswer.lean) |

The Lean proofs cover the functions on bit strings and their mathematical properties. The uniform construction of polynomial-size Boolean circuits, its bit cost, and the invocation of the threshold-game hardness theorem are written arguments. The result therefore remains **partially formalized**.

## 1. Which strings count

Use a run of $a$ ones followed by zero for a count $a$. Encode a natural number by its digit count and then its binary digits, least significant first. Zero has one digit. A rational consists of a sign bit (one means negative), the magnitude of the numerator, and the positive denominator in lowest terms. Its length is $2b(|u|)+2b(v)+3$ for $u/v$, where $b(x)=1+\lfloor\log_2(\max(1,x))\rfloor$.

A request starts with counts for buyers, projects and slots per personal curve. The rational fields follow in this order.

1. The tolerance, the total budget and the individual budgets.
2. All lengths, indexed by buyer, project, slot with the slot varying fastest.
3. All rates in the same order.

Pad individual lists to equal lengths by adding zero-width segments of slope zero at the end. The supplied table fixes the positive endpoints used in the [common subdivision](FINITE.md#1-fixing-the-common-table). A report lists the project amounts and then the prices, with the project index varying fastest. The input dimensions determine the field counts.

[Reading and then writing](../../lean/LineTape.lean) must reproduce the entire string. This rejects truncated fields, trailing bits, negative zero, zero denominators and unreduced fractions. The [market checks](../../lean/LineInput.lean) require positive buyer and project counts, budgets and tolerance, exact budget and length sums, nonnegative lengths and nonnegative nonincreasing rates. On a valid request the accepted strings are exactly canonical reports satisfying [the four conditions and both size limits](PROOF.md#1-problem-and-theorem). On any other request the sole accepted report is empty. The target then has one bit with constant predecessor zero and constant successor one.

## 2. A directed graph of simplices

Use the [finite grid](FINITE.md#3-a-finite-witness) of resolution $g$ in dimension $n=Nm k+N+Nm$, with $k$ the common slot count. In order, the coordinates are the fills, the multipliers and the prices. At an integer grid vertex $v$, take the **first** coordinate $j$ satisfying either $f_j(v/g)<v_j/g$ or $v_j=g$. With no such coordinate return color $n$. The upper-face test is part of each coordinate test. The color cannot be $j$ if $v_j=0$, and cannot exceed $j$ if $v_j=g$.

On face $d$, coordinates $d,\ldots,n-1$ are fixed at $g$ and the first $d$ are free. A simplex has a base in $\{0,\ldots,g-1\}^d$ and a permutation $\pi$ of the free axes. Starting at the base, take one unit step along each axis in that order. The resulting $d+1$ colors lie in $\{0,\ldots,d\}$, by the first fixed coordinate when $d<n$. At $d=0$ there is just the all-upper corner.

For $d>0$, an omission at position $h$ is allowed if the remaining colors are $0,\ldots,d-1$ once each. Replace the omitted color by $d$ to get a permutation $U$ on $d+1$ positions. Give the omission sign

$$
(-1)^d\,\operatorname{sgn}(\pi)\operatorname{sgn}(U).
$$

A simplex with every color once is complete. If $d<n$ it also has an upward incidence with the negative of that sign, using the unchanged color permutation. At dimension zero only the upward incidence exists and has sign $-1$.

For positive dimension a simplex missing some color below $d$ has no incidence. If all smaller colors occur and $d$ is absent, the single repeated color gives two omissions. Replacing its two occurrences in turn produces permutations differing by one transposition. A complete simplex has one omission and, below dimension $n$, the opposite upward incidence. Thus there is at most one incidence of either sign. See [the sign rule](../../lean/LinePorts.lean) and [degree proof](../../lean/LineDegree.lean).

### Crossing an incidence

* At an interior omission, interchange the steps on either side of the omitted vertex. All other vertices stay in order. The step sign reverses.
* At the first omission, raise the base along the first axis and rotate that step to the end, when possible. This becomes a last omission. The inverse lowers the base along the last axis and rotates that step to the front. The step and completed color lists rotate on $d$ and $d+1$ positions respectively, so their signs have product change $-1$.
* A last omission can never be blocked. If its axis had base zero, all retained vertices would be zero on that axis, excluding its color. If a first omission is blocked, all retained vertices are at the upper boundary on the first axis. They include color $d-1$, forcing the axis to be $d-1$. Drop that axis and its first step, leaving a complete simplex in dimension $d-1$.
* The upward move from dimension $d$ appends a free axis $d$ with base $g-1$ and prepends the step along it. Its first omission returns to the starting face. The new step permutation prepends a maximum to $d$ entries and the completed color permutation prepends a maximum to $d+1$ entries. Together with the change in dimension parity the new omission sign equals the old ordinary sign formula, opposite to the upward sign.

The [boundary argument](../../lean/LineBorder.lean) and [inverse moves](../../lean/LineReverse.lean) show that every actual crossing returns on the opposite sign. In particular there is no need to assume a path reaches the full-dimensional face.

Use sign $+1$ for predecessor $P$ and $-1$ for successor $S$. An absent sign gives the identity. Encode the origin by zero. Then $P(0)=0$, $S(0)\ne0$ and $P(S(0))=0$. We use [Goldberg and Hollender, Definition 1](https://arxiv.org/pdf/1902.07657#page=6). An answer $w$ satisfies

$$
P(S(w))\ne w \quad\text{or}\quad (w\ne0\ \text{and}\ S(P(w))\ne w).
$$

A node with both signs has both inverse equations. A node with neither also has both. Zero is excluded by the start equations. Hence every answer is a complete simplex in dimension $n$. The [last-color vertex](../../lean/LineChain.lean) supplies precisely the distinguished vertex of the earlier certificate, and [the market readout](../../lean/LineMarket.lean) passes the verifier.

Existence follows on the **finite word space**. Otherwise $P$ would be a left inverse of $S$, so $S$ would be injective and surjective. If $S(w)=0$ then $w=P(0)=0$, contradicting $S(0)\ne0$. The intermediate type allowing all dimensions is never assumed finite.


## 3. Local words and integer comparisons

The vertex word has $n$ little-endian base fields of $b(g)$ bits followed by a row-major $n\times n$ permutation matrix. Rows are steps and columns are axes. The nonempty rows and columns must both form the same initial interval of size $d$. Each has just one set bit. Active base fields are below $g$ and all other fields are zero. These tests give one encoding per simplex, including the unique zero word for dimension zero. [The parser](../../lean/LineMatrix.lean) counts occupied rows, recovers a candidate and [compares the entire encoding](../../lean/LineBits.lean). Both functions fix any malformed vertex.

The first $i$ rows determine vertex $i$ by adding each column's prefix OR to the base on free axes and setting fixed axes to $g$. Compute the $n+1$ labels once, retaining indices through $d$. Each sign test uses distinctness and the parity of inversions, with no permutation search. Compute both neighbors by selecting among the swaps, end rotations and dimension changes above. [`Valid.cached_eq`](../../lean/LineLocal.lean) identifies the cached rational functions used by the string interface with [the integer moves](../../lean/LineInteger.lean). [The integer readout proof](../../lean/LineInteger.lean) gives equality of the readouts on **all** vertex words, though acceptance is required only at solutions.

### Computing a color

Let $H$ be the height of the cube before scaling, $L$ the multiplier cap and $D$ a positive common denominator for $H/g,L,B$, all budgets, lengths and rates. The [integer implementation](../../lean/LineScale.lean) uses the product of denominators of the distinct entries. A hat denotes multiplication by $D$. Each grid coordinate becomes the integer $z=(DH/g)v$. Clip fills at $\widehat\ell_{ijh}$ and multipliers at $\widehat L$. Denote the resulting words by $y_{ijh}$ and $\lambda_i$, with $Y_{ij}=\sum_h y_{ijh}$.

For one price column write $a_i$ for its raw words and $A=\sum_i a_i$. The retracted price is $T_i/F$ with

$$
(T_i,F)=
\begin{cases}
(Na_i+D-A,ND)& A\le D,\\
(a_i,A)& A>D.
\end{cases}
$$

Both cases have $F>0$ and $\sum_i T_i=F$. Restore the project subscripts on $T,F$. Let $r_+=\max(r,0)$. The strict decrease tests are as follows, with $z$ always denoting the input word of the tested coordinate.

* A [fill](../../lean/LineClamp.lean) decreases if $z>\widehat\ell_{ijh}$ or if $z>0$ and $\widehat w_{ijh}F_j<\lambda_iT_{ij}$, where $w$ is its slope.
* A [multiplier](../../lean/LineSpend.lean) decreases if $z>\widehat L$ or if $z>0$ and
  $\sum_j T_{ij}Y_{ij}\prod_{a\ne j}F_a<\widehat b_i\prod_jF_j$.
* A [price](../../lean/LineFlow.lean) decreases exactly when

$$
D\left(T_{ij}N\widehat B+\sum_a T_{aj}(Y_{ij}-Y_{aj})_+\right)
<
zF_jN\widehat B+DT_{ij}\sum_a(Y_{aj}-Y_{ij})_+ .
$$

For the first two tests, being above the cap suffices. Within the cap a decrease requires positive input and a negative increment. For the third, multiply the price comparison by the positive denominators and move the outgoing term to the right. These comparisons use only unsigned arithmetic, including subtraction truncated at zero. Test the upper face alongside each strict comparison as in §2.

On a solution, select the vertex of color $n$. Round each fill down to $\lfloor Qy_{ijh}/D\rfloor$ ticks before summation. Take the maximum sum over buyers for each project and multiply by $\beta/Q$. Compute price ticks $\lfloor QT_{ij}/F_j\rfloor$ and give the unassigned ticks in each column to buyer zero. Divide by $Q$. [The tick proof](../../lean/LineTicks.lean) includes the nonnegativity of the leftover. This is the old-state readout, before the update.

## 4. Returning four bits per game vertex

Encode a graph on $r$ vertices by the count $r$ followed by its $r^2$ adjacency bits, with row $i$ indicating edges out of $i$. Enforce both degree bounds of two. The [reader](../../lean/LineGame.lean) allows loops, vertices with no outgoing edge and the empty game. Malformed strings represent the empty game. In the latter case the reduction still produces a valid market, using the spare pair in the graph construction.

Use the two-segment schedules of the [market proof](PROOF.md#5-encoding-a-threshold-game), with either the sparse tolerance or the [fixed-error replication](PROOF.md#9-fixed-additive-error). Sort the finite buyer and project sets by injective natural codes. For [any bijective numbering](../../lean/LineNumber.lean) an equilibrium on the numbered market pulls back to the named sets. In particular every affordable comparison bundle pushes forward with exactly the same charge and utility. Thus [decoding](../../lean/LineHard.lean) needs only the allocation prefix of an accepted report. Reading a prefix alone does not certify acceptance.

One can return an exact $1/10$-threshold-game solution using four bits per vertex. For each original decoded value $x\in[0,1]$, output the little-endian integer

$$
d(x)=\lfloor 5x\rfloor+\lceil 5x\rceil ,
$$

interpreted in tenths. This fixes multiples of $1/5$ and maps each intervening open interval to its midpoint. Values at most $1/10$ remain at most $1/10$, and values at least $9/10$ remain at least $9/10$.

For the incoming values at a vertex write $a$ for the sum of floors and $b$ for the sum of ceilings. Then $b\le a+2$. If $a=b$ the sum is unchanged. Otherwise $a<5\sum x<b$. In this case $a+b<4$ forces $b\le2$, while $a+b>6$ forces $a\ge3$. Either strict test after rounding therefore implies the same strict test before rounding. No condition is needed at equality. The [comparison](../../lean/LineTenths.lean) and [four-bit encoding](../../lean/LineDigits.lean) use exactly this argument.

This answer convention preserves the hardness reduction. A solution in tenths directly answers the original game. Conversely the decoder above supplies such a solution from every accepted market report. The external starting point is [*Pure-Circuit*, Definition 6 and Theorem 4.23](https://arxiv.org/pdf/2209.15149v3#page=41), applied at $1/10<1/6$.


## 5. Length and construction cost

Let $s$ be the request length in bits and put

$$
A=s^2(s^2+1)+s+s^2,\qquad J=4\big(83(s+2)(2s+2)+1\big)+3.
$$

[`Binary.sizes`](../../lean/LineCost.lean) bounds the vertex length by $62A(s+3)(2s+2)+A^2+1$ and every accepted report length by $(s+s^2)J$. Indeed the three input counts are at most $s$ and the common slot count is at most $Ns+1$. The bound on each rational field follows from the [height estimates](FINITE.md#4-sizes-and-reductions) with input envelope $2^{s+2}$. The extra vertex bit allows for the malformed-request case. These are bounds in terms of the **market** string length.

### Uniform construction

Here are the separate bit-cost arguments. Unary counts bound the loops even on malformed input. Parsing can stop as soon as required data are missing. Read the signed fractions, reduce by Euclid's algorithm and compare with the canonical encoding. The number of fields tested is at most cubic in the tape length, with polynomially many bits per field. Sorting the supplied breakpoints, adding the budgets and forming the common table take polynomial time. In particular the denominators of the supplied lengths count toward this cost. The [demand test](FINITE.md#2-an-exact-demand-test) uses a polynomial number of ratios and explicitly bounded sums of products. Sums use at most the sum of the input denominator lengths for a common denominator.

For the color circuit let $M$ be the maximum of $4,N,m,k,g,D,DH,DL,DB$ and all the cleared coefficients. Its binary length is polynomial in $s$. Products for the clearing factor add the bit lengths of the denominators, and the formulas for the remaining parameters use a fixed number of arithmetic stages on sums, extrema and ratios of these data. On a legal grid point each raw word, clipped word and individual fill sum $Y_{ij}$ is at most $M$. Each $T_{ij}$ and $F_j$ is at most $M^2$. The product of all column divisors is at most $M^{2m}$. The spending sum is at most $M^{2m+2}$ and either price comparison side at most $2M^5$. Thus $(2m+7)b(M)$ bits suffice for the comparisons. The constructor can mask out-of-range vertex fields to zero before arithmetic and select the original input for both outputs whenever the code is invalid.

Addition, comparison, truncated subtraction and selection take linearly many two-input gates in the word width, multiplication at most quadratically many. Build each product omitting a column directly, sharing its output among buyers. There are $n+1$ label computations, at most $n+1$ choices of active dimension and at most $n+2$ incidences per choice. For each choice, testing the required colors, calculating inversion parity and routing the new fields require only polynomially many comparisons and selections. Expanding these loops emits the circuits in polynomial time. Each gate index needs at most logarithmically many bits in the circuit length. The constructor never enumerates the mesh or the permutations. On an answer the decoder can use ordinary integer division on polynomial-length words for the output ticks and reduce the resulting fractions. This gives a direct PPAD membership argument in addition to [the weak fixed-point route](PROOF.md#4-binary-encoding-and-ppad-membership).

For hardness, the padded graph has $3r+2$ vertices and at most twice as many edges. The [schedule constructor](../../lean/LineEncode.lean) sorts only actual elements of the finite sets. Its index types use a fixed nesting depth of sums, pairs and finite indices, whose injective codes have polynomial bit length. Enumerate the arcs by row and column, and the two buyer and project sets with their copy indices. For fixed positive rational error the copy count is cubic in the unreplicated buyer count with a constant depending on the error. Hence the two-segment arrays, even written densely, have polynomial length in the graph encoding. Computing the means uses the same product-of-denominators bound as above. Threshold comparison and four-bit rounding are then exact rational operations of polynomial bit cost.

## 6. Reproduction

Run the commands in the [verification section](README.md#verification). The [circuit generator](check_line.py) starts at a common table. It constructs Boolean gates for the two neighbors and for reading ticks at a solution. Its small-grid test compares every input against an independent pairing by shared geometric faces. Its market test uses the one-buyer example of [§3 of the certificate proof](FINITE.md#3-a-finite-witness).

The following values also specify a direct test of [the Lean string interface](../../lean/LineInterface.lean). Interpret each word as a little-endian integer with the indicated length, including all high zeros.

| Word | Bits | Integer |
| --- | ---: | ---: |
| Request | 65 | 26140960328931999381 |
| Solution vertex | 72 | 776675169875110037631 |
| Predecessor | 72 | 2455328884980725745791 |
| Successor | 72 | 776675169875110037631 |
| Accepted report | 94 | 14013288061552096573340516350 |

The solution is a sink. The successor fixes it and the predecessor differs. The decoded funding is $2340795/585893$ and the price is one. This is a local check of the answer, independent of the length of the path starting at zero.
