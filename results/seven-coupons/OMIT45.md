# Seven coupons with omitted triples, four and five draws

**Theorem.** Independently sample $k$ triples from the same arbitrary probability law on the 35 triples of $[7]$. With the sampled triples omitted, success means their intersection is empty. For $k=4,5$, put
$$
 r_4=\sqrt[3]{58},\qquad r_5=\sqrt{14},\qquad
 L_k=1-\left(\frac{r_k}{4+r_k}\right)^{k-1}.
$$
Then $\alpha_{\max}(7,3,k)=L_k$. All maximizers are obtained by choosing a triple $A$, putting mass $r_k/(4+r_k)$ on $A$ and mass $1/(4+r_k)$ on each of the four triples in its complement. All other masses vanish.

| Draws | Maximum success | Mass on $A$ |
|---:|---:|---:|
| 4 | 0.881051580407… | 0.491797396575… |
| 5 | 0.945434230775… | 0.483314773547… |

This concerns the $b=3$ question in [Zderzhikov and Shabanov, §8, p. 38](https://arxiv.org/pdf/2611.38970v1#page=38). The proofs use finite, exact certificates. Run [omit4.py](omit4.py) for $k=4$ and [omit5.py](omit5.py) with [omit5.json](omit5.json) beside it for $k=5$. Both checks use standard Python 3.10 or later. Numerical searches located coefficients, and the proofs require only the displayed formulas, the supplied integer data and the finite tests below.

## Optimization on a fixed support

Call a list **compatible** if some triple $A$ has the property that every entry equals $A$ or is disjoint from $A$. Write $B=[7]\setminus A$. Suppose the whole support is compatible with this choice of $A$. If $h=p(A)<1$, let $q_i$ be the four conditional masses of the triples $B\setminus\{i\}$ given that a draw is not $A$.

Sampling both sides guarantees success. If every draw lies inside $B$, success requires seeing all four excluded labels. Its conditional probability is $24\prod_i q_i$ for four draws and $60\prod_i q_i$ for five. In the latter case there are $5!/2!=60$ orders for each choice of repeated label, and summing the extra factor gives $\sum_i q_i=1$. Thus uniform conditional masses are uniquely optimal by AM–GM. The resulting failure probability, including the endpoint $h=1$, is
$$
 h^k+a_k(1-h)^k,\qquad a_4=1-24/256=58/64,\quad a_5=1-60/256=196/256.
$$
Strict convexity gives the unique minimum at $h/(1-h)=a_k^{1/(k-1)}=r_k/4$. Its value is $h^{k-1}$, proving attainment.

## How the certificates give global optimality and all equality cases

Distinguish $k-2$ roots among the draws. For any fixed values of the roots the remaining two triples $Z,W$ are independent with the original law. Partition the coupon set by the membership bits in the roots. For any cell $C$ define
$$
 M_C(Z,W)=|C||C\cap Z\cap W|-|C\cap Z||C\cap W|.
$$
For nonempty $C$, this is the inner product of centered incidence vectors
$\sqrt{|C|}(\mathbf{1}_{i\in Z}-|C\cap Z|/|C|)_{i\in C}$ and its counterpart for $W$. Empty cells give zero. Write the **profile** of a triple for the list of its cell counts.

At each root configuration, the kernel $K(Z,W)$ below is a sum of inner products. Scalar factors depending on a profile multiply the vector at that argument. A product of inner products is an inner product by taking all pairwise products of coordinates. For each term the conditional expectation is the squared norm of the mean vector. Hence $\mathbb E K\ge0$. This also holds after averaging over root choices, provided their ordering depends only on the roots. Write $\overline K$ for the stated average.

For $q$ the full list of draws, both certificates give
$$
 \Delta_k(q)=L_k-\mathbf{1}_{\cap q=\varnothing}-\overline K(q)
 \begin{cases}
 =0 & \text{if compatible},\\
 >\epsilon_k & \text{otherwise},
 \end{cases}
 \qquad \epsilon_4=1/200,\quad \epsilon_5=1/500.
$$
Taking expectations proves the quantitative bound
$$
 L_k-\Pr(\text{success})\ \ge\ \epsilon_k\Pr(q\text{ is incompatible}).
$$

At equality **every** list of $k$ support triples, repetitions allowed, is compatible. In particular two support triples cannot meet in one point. If there are disjoint support triples $S,T$, let $z$ be the seventh coupon. Every other support triple must be $z$ together with two points of $S$, or $z$ together with two points of $T$. The two kinds cannot coexist since they would meet only at $z$. The whole support is therefore compatible.

If there is no disjoint pair, take any successful list of support triples, which exists since $L_k>0$. Being compatible and having no disjoint pair, this list must consist of triples inside a four-set $B$ and contain all four such triples. Any other triple meeting $B$ in one or two points meets some supported $B$-triple in one point. The only possible triple outside $B$ is thus its complement, which would give a disjoint pair. The support again fits the fixed-support calculation above. That calculation in particular excludes $h=0$ from equality. This proves the claimed characterization once the two certificates are checked.

## Four draws

Average over all 24 permutations of the four positions, with multiplicities. The first two triples $X,Y$ are roots. Set $j=|X\cap Y|$ and use the cells in this order
$$
 I=X\cap Y,\quad D=X\setminus Y,\quad E=Y\setminus X,\quad O=[7]\setminus(X\cup Y).
$$
Write $r=r_4,\ L=L_4$, and set
$$
\begin{aligned}
 c&=(r^2/4-1)/3,\quad d=-r/4,\quad u=-(r+1)/3,\quad v=-(r-1)/3,\\
 P&=\tfrac12[(2-d)L-2+((3-d^2)L-3)/2],\qquad R=(2-d)L-2-P,\\
 T&=6(L-1)-d^2L-4(uP+vR),\\
 H&=\tfrac12[6(L-1)-dcL-2(uP-vR)-u^2P-v^2R],\\
 U&=79/100,\qquad V=(2-c)L-U,\\
 G&=(3-c^2)L/2-U+V,\qquad W_0=r^2T/4+rH+U+1-L.
\end{aligned}
$$
The numbers $L,P,R,T,U,V,G,W_0,TU-H^2$ are strictly positive, so the matrix with rows $(T,H),(H,U)$ is positive definite. These signs are checked exactly. The script calls $W_0$ `W`.

Use the table entries $a,b,e,g$ for the profile of $Z$, and primes for $W$. Then
$$
\begin{array}{c|l}
 j & K\\ \hline
 0 & Paa'+Rbb'\\
 1 & aa'+M_Dbb'+M_Oee'\\
 2 & Taa'+H(ab'+ba')+Ubb'+Vee'+W_0M_Igg'\\
 3 & Laa'+GM_Ibb'.
\end{array}
$$
Every decimal in these tables is exact.

**$j=0$**

| Profile | a | b |
|:---:|---:|---:|
| 0021 | u | v |
| 0030 | 1 | -1 |
| 0111 | 6.899 | 0 |
| 0120 | -3.547 | -0.343 |
| 0201 | u | -v |
| 0210 | -3.547 | 0.343 |
| 0300 | 1 | 1 |

**$j=1$**

| Profile | a | b | e |
|:---:|---:|---:|---:|
| 0012 | -1.119 | 0 | 0 |
| 0021 | -1.491 | 0 | 0.722 |
| 0102 | -0.199 | 1.079 | 0 |
| 0111 | -0.513 | 0.907 | 0.423 |
| 0120 | -0.442 | 0.774 | 0 |
| 0201 | 0.729 | 0 | 0.718 |
| 0210 | -0.099 | 0 | 0 |
| 1002 | 0.810 | 0 | 0 |
| 1011 | 0.575 | 0 | 0.246 |
| 1020 | 0.458 | 0 | 0 |
| 1101 | 1.148 | 0.893 | 0.343 |
| 1110 | 0.620 | 0.567 | 0 |
| 1200 | 1.726 | 0 | 0 |

**$j=2$**

| Profile | a | b | e | g |
|:---:|---:|---:|---:|---:|
| 0003 | 1 | 0 | 0 | 0 |
| 0012 | 0.953 | 0 | -2.003 | 0 |
| 0102 | 0.953 | 0 | 2.003 | 0 |
| 0111 | 0.076 | 0 | 0 | 0 |
| 1002 | -0.273 | 0 | 0 | 1.092 |
| 1011 | -0.710 | 0 | -0.026 | 0.776 |
| 1101 | -0.710 | 0 | 0.026 | 1.149 |
| 1110 | -r/2 | -1 | 0 | 1 |
| 2001 | -0.943 | 0 | 0 | 0 |
| 2010 | 0 | 1 | -1 | 0 |
| 2100 | 0 | 1 | 1 | 0 |

**$j=3$**

| Profile | a | b |
|:---:|---:|---:|
| 0003 | d | 0 |
| 1002 | 0.167 | 1.238 |
| 2001 | c | 1 |
| 3000 | 1 | 0 |


The verifier uses the seven rows of the binary incidence matrix of the draws, sorted to remove coupon relabelings. Start with seven empty rows. To add a column, for each row type $t$ with multiplicity $n_t$ choose $0\le m_t\le n_t$, with $\sum_t m_t=3$, and extend $m_t$ copies by one and the others by zero, in sorted order. This is exhaustive since deleting the last column recovers the previous sorted rows and the multiplicities chosen at that step. After four columns, test compatibility by trying each of the 35 possible $A$, then compute $\Delta_4$ by direct substitution. The exact counts are

| $j$ | zero | above $1/200$ |
|---:|---:|---:|
| 0 | 16 | 74 |
| 1 | 0 | 257 |
| 2 | 17 | 178 |
| 3 | 11 | 24 |
| Total | 44 | 533 |

All 577 ordered patterns are tested. Up to draw order these give 10 zeros and 52 strictly positive cases. The arithmetic reduces powers by $r^3=58$. Since $x^3-58$ is Eisenstein at 2, a reduced expression is zero exactly when all three rational coefficients vanish. Otherwise rational bisection in $3<r<4$ eventually separates its value from zero by interval bounds.

## Five draws

Here is the full decoding of [omit5.json](omit5.json). It supplies 33 small blocks. An integer pair $[a,b]$ encodes $a+b\sqrt{14}$. The top-level positive integers S and D are stored as "scale" and "denominator".

1. Choose each of the ten sets of three root positions with weight $1/10$. Among the six orders $X,Y,T$ of those positions keep the ones minimizing
$$
 (|X\cap Y|,\ |X\cap T|,\ |Y\cap T|,\ |X\cap Y\cap T|)
$$
lexicographically. Average uniformly over the tied orders, retaining multiplicities. Their number is one, two or six. The four digits of this minimum are the root label. This ordering is independent of the two remaining draws. The kernel is symmetric in those draws, and averaging over the ties makes the entire result invariant under draw permutations.

2. Number the eight cells $0,\ldots,7$ by the three membership bits in $X,Y,T$, with the bit for $X$ most significant. For every data block $[\text{label},c,M,A,G]$ with the chosen root label, list the possible profiles in ascending lexicographic order. These are the eight-tuples of nonnegative integers summing to three and bounded by the corresponding cell sizes. When $c\ne-1$, keep only profiles having strictly between zero and the full number in cell $c$. On discarded profiles all features are zero.

3. For a retained profile at column $i$, let $m_i$ be column $i$ of $M$ divided by $12S$, and $a_i$ column $i$ of $A$ divided by 12. Empty arrays give zero contributions. With $i,j$ the profiles of $Z,W$, use
$$
 m_i^\mathsf T m_j+a_i^\mathsf T(G/D)a_j .
$$
When $c\ne-1$, multiply this expression by $M_{C_c}(Z,W)$ for cell $C_c$. Add all matching blocks. Every nonempty $G$ is symmetric with each diagonal entry strictly greater than the sum of absolute values of the other entries in its row. Thus it is positive definite, as follows also by using $2|xy|\le x^2+y^2$ on cross terms. These inequalities, the column counts and the matrix sizes are verified directly. This proves the required inner product property with the supplied coefficients.

4. Build representatives by starting with the empty list and repeatedly appending each of the 35 triples, keeping one result per equivalence class under coupon and draw permutations. A canonical key is the lexicographically least sorted list of seven incidence rows over all column permutations, with each row encoded as a binary integer. This is exhaustive by induction, since any permutation sending a prefix to its representative sends the new triple to one of the 35 candidates. The class counts for lengths one through five are $1,4,14,62,272$.

5. For each final representative test compatibility against all 35 choices of $A$ and evaluate $\Delta_5$ from the blocks. All 15 compatible outcomes give exactly zero. All other 257 give strictly more than $1/500$. To keep the calculation integral the script scales the kernel average by $60\cdot144 S^2 D$ and uses $r_5/(4+r_5)=2\sqrt{14}-7$. The sign of an opposing pair of terms is decided by comparing $a^2$ with $14b^2$.

Both finite checks passed. These results concern the individual horizons four and five only. No conclusion here depends on a longer-horizon argument, and no claim is made about simultaneous domination, mean collection time or priority.

## Certificate construction notes

For five draws a further check ran the pointwise test before collapsing the last extension to equivalence classes. The 62 four-draw representatives times 35 possible final triples gave 68 compatible lists and 2,102 incompatible lists, all satisfying the claimed test.

The search used a scalar feature on each root label and centered incidence features for individual cells. At a compatible root, for every candidate maximizing support containing it, the weighted sum of each feature over that support must be zero. These linear constraints can be imposed before fitting. The remaining search used low-rank factors and a small positive diagonal reserve on the constrained coordinates. After rounding the factors, a linear correction to the reserve enforced the compatible equations. The resulting eight nonempty correction matrices are all strictly diagonally dominant. The exact verification above checks the resulting data directly, with no assumptions on the search or its convergence.
