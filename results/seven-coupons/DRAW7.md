# Seven independent draws of triples from seven coupons

**Theorem.** Let $r=2.405008387608\ldots$ be the unique positive solution of
$$
 (r+1)^6-r^6=1365.
$$
For the problem of [Zderzhikov and Shabanov, §8, p. 38](https://arxiv.org/pdf/2611.38970v1#page=38), over all i.i.d. probability laws on the 35 triples,
$$
 \boxed{\alpha_{\max}(7,4,7)=L=
 1-\frac{4(r+1)^7-3r^7+4^7-4}{(r+4)^7}
 =0.918115855429\ldots.}
$$
All attaining laws are obtained by giving a triple $A$ mass $r/(r+4)$, each of the four triples in its complement mass $1/(r+4)$, and every other triple mass zero.

The finite certificate uses [draw7.py](draw7.py) and [draw7.json](draw7.json). Run **python3 -IB draw7.py** in their directory with Python 3.10 or newer. Verification uses only the standard library and integer arithmetic after reading the rational coefficients.

## Attainment and uniqueness on a partition

An anchor of a list is a triple $A$ such that every entry equals $A$ or is disjoint from $A$. Call the list compatible if it has an anchor. In the five-element family associated with an anchor, success requires $A$ and at least two distinct other triples. Write $h=p(A)$. The endpoints $h=0,1$ give zero. Otherwise, condition on exactly $m$ draws in the complement. The success probability is $1-\sum_i q_i^m$ for $2\le m\le6$ and zero otherwise, where the $q_i$ are the four conditional masses. Each contributing term is uniquely maximized at uniform conditional weights by strict convexity.

Set $s=4h/(1-h)$. Using unnormalized weights $s,1,1,1,1$, failure has total weight $4^7+s^7+4((s+1)^7-s^7-1)$, by distinguishing no anchor, only the anchor, or the anchor and just one other type. Thus
$$
 f(s)=1-\frac{4(s+1)^7-3s^7+4^7-4}{(s+4)^7},
 \qquad f'(s)=\frac{84[1365-((s+1)^6-s^6)]}{(s+4)^8}.
$$
The difference of sixth powers is strictly increasing on the nonnegative axis. This proves the claimed value and uniqueness within the family.

## The conditional squares

Consider a seven-list $q$. For each choice of two positions $U,V$, let $p$ be the remaining five draws. Average over all $120$ orders of $p$, counting repetitions. Use the following kernel when the ordered prefix matches its representative's incidence signature, and use the **zero kernel** otherwise. Neither the choice of ordering nor any kernel parameter depends on $U,V$.

Split the seven coupons into cells with identical incidences across the ordered five draws. To order the cells start with one set and, for each draw, split every current cell into its members and nonmembers, in that order, discarding empty sets. Write $C_j$ for the resulting cells, indexed from zero. The profile of $U$ is $a=(|C_j\cap U|)_j$, and similarly $b$ for $V$. For each prefix representative $i$ the kernel is a sum of terms
$$
    m_j(U,V) F_{ij}(a)^{\mathsf T} H_{ij} F_{ij}(b),
 \qquad
 m_j(U,V)=
 \begin{cases}
 1 & j=-1,\\
 |C_j|\,|C_j\cap U\cap V|-a_j b_j & j\ge0.
 \end{cases}
$$
For $j\ge0$, the multiplier is the inner product of the centered incidence vectors of $U,V$ restricted to $C_j$, each scaled by $\sqrt{|C_j|}$. Every $H_{ij}$ is positive definite, so the displayed term is a Gram kernel by taking tensor products. Conditional on the five draws, its expectation under independent identical draws $U,V$ is the squared norm of a mean vector. Hence the expectation of the sum is nonnegative. The same applies to the average over all orders, including the zero contributions and then to the average $\overline K(q)$ over all 21 choices of the pair.

## Enumerating and aligning lists

Represent each triple by a seven-bit mask. A label permutation just permutes the seven incidence rows of a list, so their sorted multiset determines its orbit under relabeling. To allow permutations of the draws as well, sort columns by two invariants, the sorted three degrees of their coupons in the list and the sorted intersection sizes with all columns including themselves. Break ties in every way, retaining the lexicographically least sorted multiset of rows. Equivalent lists allow the same choices, and coincident canonical forms exhibit the two permutations explicitly.

Starting at the empty list extend each current representative by one triple per profile. Permutations inside cells act transitively on triples of the same profile and fix all previous draws, so this loses no orbit. Deduplicate by the preceding canonical form. The counts at lengths one through seven are $1,4,14,62,272,1307,6178$. The program numbers representatives in insertion order, using increasing masks to populate a dictionary retaining the last triple for each profile in first-occurrence order.

For alignment use the sorted multiset of five-bit incidence rows of the ordered prefix. For each of the 272 representatives record this signature after every permutation of its columns, together with the inverse permutation. Lookup of an actual prefix then gives every order restoring its representative's signature, including repeated columns. Matching signatures allow a bijection of labels respecting every cell. The denominator for the two averages together is always $21\cdot120=2520$, regardless of how many orders match. The program combines duplicate ordered cell lists with their multiplicities. This procedure makes $\overline K$ invariant under permutations of labels and positions.

## Decoding the data

Set $t=6r+3$. Substitution in the stationary equation gives
$$
 t^5+30t^3+81t-1769040=0.
$$
Each string gives rational coefficients in ascending powers of $t$, with trailing zeros omitted. The entry L gives the claimed maximum in that basis. The remaining keys are pairs $i;j$. Each has two arrays. The first gives the lower triangle of the symmetric matrix $H_{ij}$, row by row, or the empty array for the one-dimensional matrix $(1)$. Missing terms contribute zero.

List profiles of the 35 possible additional draws. For a cell block keep only profiles with $0<a_j<|C_j|$, since its multiplier vanishes otherwise. A profile is special if adding a triple of that profile to the prefix gives a compatible list. This is independent of the particular triple by within-cell symmetry. The second array gives the feature vectors of all nonspecial profiles in lexicographic profile order, concatenated, in units of $10^{-4}$. For empty first arrays all special features are zero. Otherwise the special features follow these rules, in lexicographic order.

* For a cell block the single special feature is $(1)$.
* For a scalar block with five possible anchors, use $(-r/4),((r^2/4-1)/3),(1)$.
* For a scalar block with two possible anchors, use $(-1/3,-r/3),(1,0),(-r/3,-1/3),(0,1)$.
* For a scalar block with a unique anchor count the disjoint triples of each special profile. Let $u$ be the first profile with largest count. Use those counts as weights, except that the anchor profile receives weight $r$. For all profiles other than $u$, take standard basis vectors in order. The remaining row has entries $-w_y/w_u$ in coordinates $y\ne u$.

These rows center the features under the proposed optimizers supporting the given prefix. This motivates the construction but is not an assumption in verification. To find the data, the 34 compatible equations were treated as linear constraints on 114 Gram entries. A numerical nullspace search gave positive definite blocks of dimension at most four. The other rows were fitted by minimizing the sum of squared violations with a margin using sparse orbit contributions. Finally the free Gram entries were rounded, pivot entries solved exactly in the root field, and all nonspecial features rounded. No numerical search result is needed as evidence.

## Exact check and global conclusion

The checker reduces products by the monic equation for $t$. It uses a common denominator $D$ for the matrix entries and $L$, and a feature scale $S=270000$. It checks the value of $L$ by cross multiplication. It encloses $t$ between 17 and 18 by integer bisection with denominator $10^{80}$, verifying the opposite endpoint signs of the strictly increasing quintic. Lower bounds for individual terms establish strict positivity. Exact zeros are coefficientwise. All leading principal minors are checked for the nontrivial Gram matrices.

For every seven-list, with $\overline K$ the average just specified, it verifies
$$
 L-\mathbf{1}_{\cup q=[7]}-\overline K(q)
 \begin{cases}
 =0&\text{on all 34 compatible orbits},\\
 >1/1000&\text{on all 6144 incompatible orbits}.
 \end{cases}
$$
Averaging over the i.i.d. draws, this gives
$$
 L-\Pr(\text{cover})\ge \tfrac1{1000}\Pr(\text{incompatible seven-list}).
$$
At equality all seven-lists of positive-mass triples are compatible, including lists with repeats. In particular no two support triples intersect in one coupon. Since $L>0$, there exists a covering support list, hence two disjoint support triples $S,T$. Let $z$ be the remaining point. To avoid singleton intersections, every other support triple must contain $z$ and two points from one of $S,T$. Both kinds cannot occur, since they would meet only at $z$. Thus the entire law lies on a single partition. The strict optimization above now gives every equality case.

This proof concerns only the seven-draw objective.
