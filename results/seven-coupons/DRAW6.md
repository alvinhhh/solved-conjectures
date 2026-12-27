# Six independent draws of triples on seven coupons

**Theorem.** Let $r$ be the unique positive root of $r^4+2r^3+2r^2+r-68=0$. Then
$$
 \boxed{\alpha_{\max}(7,4,6)=L=
 \frac{180r^4+1200r^3+3780r^2+6120r}{(r+4)^6}
 =0.8590715162857\ldots .}
$$
The only attaining i.i.d. laws put mass $r/(r+4)$ on one triple and mass $1/(r+4)$ on each of the four triples in its complement.

This extends the [five-draw proof](DRAW5.md) for [Zderzhikov–Shabanov §8, p. 38](https://arxiv.org/pdf/2611.38970v1#page=38). The two files [draw6.py](draw6.py) and [draw6.json](draw6.json) suffice to check the finite calculation. Run `python3 draw6.py` in this directory with Python 3.10 or newer. Only the standard library is required.

## Attainment and reduction

Use the five-draw proof's definitions of compatibility, anchors, cells, profiles and Gram kernels. In particular a list is compatible if all its draws belong to a single family consisting of a triple $A$ and the four triples disjoint from $A$. In that family the same strict convexity argument applies with $2\le m\le5$ draws disjoint from $A$. Writing $s=4p(A)/(1-p(A))$, uniform conditional masses then yield
$$
 f_6(s)=\frac{180s^4+1200s^3+3780s^2+6120s}{(s+4)^6},
 \qquad
 f_6'(s)=-\frac{360(s^4+2s^3+2s^2+s-68)}{(s+4)^7}.
$$
The endpoints give zero and the derivative has a single positive zero, proving the characterization on a partition.

## Six-draw certificate

For each six-list choose an unordered pair of positions for the last two draws $U,V$, uniformly over 15 choices. For the initial four draws, average over the orders that yield the signature of their representative, exactly as in the five-draw proof. There are 62 possible initial representatives, numbered in the order returned by `reps(4)` in [draw6.py](draw6.py). The lookup `mapping()` generates each signature from its representative and records the inverse permutations. Thus each order restoring that signature is counted, including multiplicities from repeated draws. The common averaging denominator used in the checker is $15\cdot24=360$.

For every key $(i,j)$ in [draw6.json](draw6.json) the same kernel contribution is used as for five draws,
$$
 m_j(U,V) F_{ij}(a)^{\mathsf T} H_{ij} F_{ij}(b).
$$
Here $i$ indexes the initial representative, $a,b$ are profiles in its nonempty cells and $j=-1$ means $m_j=1$. For a cell $C_j$ with zero-based index $j\ge0$, use
$m_j=|C_j||U\cap V\cap C_j|-a_j b_j$.
Only profiles meeting that cell partially can contribute. The kernel has nonnegative expectation by the centered incidence vector and tensor product argument of the five-draw proof.

The first array of each key gives the lower triangle of $H$, row by row in ascending powers of $r$ through degree three with trailing zeros omitted, or the empty array for $H=(1)$. A profile is special if extending the initial draws by a triple of that profile preserves compatibility. The second array gives the concatenated nonspecial feature vectors in lexicographic profile order in units of $10^{-5}$. Unlisted rows contribute zero. For a nonempty first array the special features are determined as follows.

* A cell block uses the single feature $(1)$. A cell that some anchor meets partially has no special rows in its cell block.
* With five possible anchors, use scalar-block rows $(-r/4),((r^2/4-1)/3),(1)$ in lexicographic order.
* With two possible anchors, use $(-1/3,-r/3),(1,0),(-r/3,-1/3),(0,1)$.
* With a unique anchor, assign each special profile weight equal to its count among triples disjoint from the anchor, and give the anchor profile weight $r$. Choose $u$ as the first profile attaining the largest count among disjoint triples, before assigning the anchor weight. Use standard basis vectors for all profiles other than $u$ in lexicographic order. For $u$ use the vector with entries $-w_y/w_u$ in the corresponding coordinates $y\ne u$. Thus the weighted sum is zero.

The checker uses a feature scale of $1200000$ and a common denominator for the matrices and $L$. It checks the defining expression for $L$ by multiplication, tests all leading principal minors for positivity, and reduces products using $r^4=68-r-2r^2-2r^3$. For signs it encloses $r$ by bisection with denominator $10^{60}$, verifies the endpoint signs, and lower-bounds each term separately. Exact zeros have all coefficients zero.

## Exhaustion and conclusion

The orbit generator extends each shorter representative by one draw per profile. Within-cell permutations fix earlier columns and act transitively on the draws of each profile. For canonicalization, give each coupon its number of appearances in the list and each column the sorted three counts of its coupons. Sort columns by this invariant and permute within ties in every way. The least sorted multiset of seven binary incidence rows over those permutations is a complete invariant. Indeed equivalent lists have identical choices after tie-breaking, and any matching multisets exhibit row and column bijections. The successive counts are $1,4,14,62,272,1307$.

The checker verifies that $L-\mathbf{1}_{\cup q=[7]}-\overline K(q)$ is zero on all 24 compatible orbits and strictly greater than $1/200$ on the other 1283. Hence
$$
 L-\Pr(\text{cover in six draws})\ge\tfrac1{200}\Pr(\text{incompatible six-list}).
$$
At equality every six-list of support triples is compatible, so no two support triples meet in one point. A covering support list exists, giving two disjoint support triples. Every additional triple must use the seventh coupon and two points of one of those two triples. Both sides cannot occur, since then two triples would meet only in the seventh coupon. Thus the support fits one partition, completing the proof.
