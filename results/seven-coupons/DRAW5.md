# Seven coupons, five independent draws of triples

**Theorem.** Set $r$ equal to the unique positive root of $2r^3+3r^2+2r-42=0$. Over all i.i.d. laws on triples of seven coupons,
$$
  \boxed{\alpha_{\max}(7,4,5)=L=
  \frac{120r^3+600r^2+1260r}{(r+4)^5}
  =0.759108337215\ldots .}
$$
All maximizers are obtained by choosing one triple $A$ of mass $r/(r+4)$, giving each of the four triples in its complement mass $1/(r+4)$, and giving all other triples mass zero.

This settles the five-draw, drawn-triple case of the question in [Zderzhikov–Shabanov, v1, §8, p. 38](https://arxiv.org/pdf/2611.38970v1#page=38). The exact finite certificate consists of [draw5.py](draw5.py) and [draw5.json](draw5.json). Run `python3 draw5.py` with Python 3.10 or newer. The checker uses only the standard library.

## Optimization on a partition

Call a list compatible if for some triple $A$ every entry either equals $A$ or misses $A$ entirely. Such a list covers precisely when it contains $A$ and at least two different triples in the complement. For any law on that support write $h=p(A)$. The endpoints $h=0,1$ give zero. For $0<h<1$, conditional on exactly $m$ draws in the complement, success has probability $1-\sum_i q_i^m$ for $2\le m\le4$, and zero otherwise. Here $q_i$ are the four conditional masses. Each contributing term is uniquely maximized at equal masses by strict convexity. Set $s=4h/(1-h)$. Then the success probability with these equal masses is
$$
 f_5(s)=\frac{5s(4^4-4)+10s^2(4^3-4)+10s^3(4^2-4)}{(s+4)^5},
 \qquad f_5'(s)=\frac{-120(2s^3+3s^2+2s-42)}{(s+4)^6}.
$$
This proves attainment and uniqueness on each partition.

## A finite inequality for arbitrary laws

For three fixed initial draws $p=(X,Y,Z)$ we define a positive semidefinite kernel on the two remaining draws $U,V$. We average over all ten choices of the two remaining positions in a five-list $q$, using the following order convention.

Encode subsets as seven-bit masks. The fourteen representatives of three initial draws are the ordered triples in `prefixes` in the checker, numbered from zero. For any order on the three draws form eight cells by starting with the full set and splitting every cell first into members and then nonmembers of each successive draw. Keep empty cells for the signature, the ordered list of eight sizes. Use all permutations of the three positions whose signatures match a representative, with equal weight, counting repetitions. This choice depends only on the initial three draws. Exactly one representative index $i$ occurs. The checker tests that fact on every prefix it uses. Matching signatures give a relabeling by bijections within corresponding cells.

Now omit empty cells and number the remaining cells starting at zero. For any last draw $U$ its profile $a$ is the list of sizes $|U\cap C|$ in cell order. Define $b$ similarly for $V$. Each key `i,j` in the JSON specifies a contribution
$$
    m_j(U,V) F_{ij}(a)^{\mathsf T} H_{ij} F_{ij}(b).
$$
For $j=-1$, $m_j=1$. Otherwise for cell $C=C_j$ set
$$
 m_j=|C|\,|U\cap V\cap C|-|U\cap C|\,|V\cap C|.
$$
This is the inner product of the centered incidence vectors on $C$, each multiplied by $\sqrt{|C|}$. With $H_{ij}$ positive definite the contribution is a Gram kernel by taking tensor products, and so is the sum. In particular its conditional expectation over the independent identically distributed $U,V$ is nonnegative, the squared norm of the mean vector. The same holds for the specified order average and for the unconditional average over choices of positions.

### Reading the certificate

Let $t=2r$. Each key has two arrays. The first gives the lower triangle of the symmetric matrix $H$, row by row. Strings contain rational coefficients in ascending order in $1,t,t^2$, with trailing zeros omitted. An empty first array specifies the one-dimensional matrix $(1)$.

List the profiles realized by the 35 triples. For a cell block keep only profiles with $0<a_j<|C_j|$, since all other rows give zero. A profile is special if adjoining its triple to the three initial draws gives a compatible list. This is independent of the triple chosen within the profile by within-cell permutations.

* If the first array is empty, all special features are zero. Otherwise use the special features in lexicographic profile order. For cell blocks there is one, equal to $1$. For scalar blocks they are listed below, one vector per row.
* The second array contains all other feature vectors by lexicographic profile order, concatenated, in units of $1/1000$.

$$
\begin{array}{c|l}
 i & \text{successive special scalar-block features}\\\hline
 0& (-r/4),\ ((r^2/4-1)/3),\ (1)\\
 1& (1,0,0),\ (-r/2,-1/2,-1/2),\ (0,1,0),\ (0,0,1)\\
 2& (1,0,0,0),\ (-r,-1,-1,-1),\ (0,1,0,0),\ (0,0,1,0),\ (0,0,0,1)\\
 7& (-1/3,-r/3),\ (1,0),\ (-r/3,-1/3),\ (0,1)\\
 11& (1,0,0),\ (-2,-1,-r),\ (0,1,0),\ (0,0,1)
\end{array}
$$
These rows were chosen to have mean zero under every proposed maximizing law supporting the prefix. The entries of the small matrices are then constrained linearly by requiring equality for every compatible five-list. This describes how to search for the certificate. Verification does not assume success of any search algorithm.

### Exact verification

Write $\overline K(q)$ for the resulting average. The checker verifies
$$
 L-\mathbf{1}_{\cup q=[7]}-\overline K(q)
 \begin{cases}
 =0 &\text{on all 15 compatible orbits},\\
 >1/100 &\text{on all 257 incompatible orbits}.
 \end{cases}
$$
It builds representatives from the empty list by extending each current representative with every one of the 35 draws. This suffices by induction, since a relabeling of the earlier draws sends the next draw to another available triple. To discard repeats, encode each coupon by its incidence row across the draws. A sorted multiset of these rows is a complete invariant under coupon permutations. Mark as seen all such multisets obtained by permuting columns of each new representative. The counts for one through five draws are $1,4,14,62,272$. The averaged kernel and both tests are invariant under these two permutation actions. For each representative the checker tests all 35 candidate anchors for compatibility.

All arithmetic uses $t^3=168-4t-3t^2$ and common integer scaling. The checker verifies that $4.479488465387<t<4.479488465388$ by substituting both endpoints in the cubic, which is strictly increasing on the positive axis. It uses each term's lower bound on this interval for strict positivity, and coefficientwise zero for equality. It checks the formula for $L$ by multiplication and every leading principal minor of each nontrivial Gram matrix for positivity. Internally the matrix scale is a common denominator $D$, the feature scale is $6000$, and the two averages are implemented together with denominator $60$.

## Global optimality and equality

Taking expectations gives
$$
 L-\Pr(\text{cover in five draws})
 \ \ge\ \tfrac1{100}\Pr(\text{incompatible five-list}).
$$
At equality every five-list from the support must be compatible, including lists with repetitions. In particular two support triples cannot meet in one point. As $L>0$, a covering support list exists and by compatibility contains disjoint triples $S,T$. Let $z$ be the remaining coupon. Any further support triple avoids intersections of size one with either $S$ or $T$, so must consist of $z$ and two points in one of them. Both kinds cannot occur since they would meet only at $z$. Thus the support fits a single partition. The preceding strict optimization proves all equality cases.
