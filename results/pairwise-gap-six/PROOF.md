# The pairwise independent correlation gap on six elements

Let $N=\{1,\ldots,6\}$. Call a function on its subsets admissible if it is nonnegative, monotone and submodular. At fixed inclusion probabilities $x_i$, let $f^+(x)$ be the largest expected score over all laws on subsets, and $f^{++}(x)$ the largest over pairwise independent laws. For the latter we prescribe the two-point probabilities $x_ix_j$ for every distinct pair.

**Theorem.** For every admissible $f$ and every $x\in[0,1]^6$,
$$
             f^{++}(x)\ \ge\ \frac{230}{311}f^+(x).
$$
The constant is sharp. This gives $G(6)=311/230$, answering [Question 1, p. 9, of Reperta Laboratory and Jehu Lara](https://hexagonmath.org/pdf/2612.06735v1#page=9).

The extremal example is theirs. For the reverse bound we optimize over a law, a score and a quadratic majorant together. A minimizer with a suitable tie rule has at most five atoms. Keeping its first-order conditions, including the ones towards sets **outside** the support, makes the remaining cases amenable to integer certificates.

## 1. The sharp example

Partition the six labels into blocks of sizes $3,2,1$. For a set meeting these blocks in $A,B,w$ points respectively take
$$
               f=6-(1-w)(3-A)(2-B).
$$
This counts the triples met by the set, one triple for each choice of one label in each block. Each hit indicator is admissible. Give every label in a block the corresponding marginal $\alpha,\beta,\gamma$ where
$$
            (\alpha,\beta,\gamma)=(99,95,117)/311.
$$
Selecting one whole block with these probabilities gives $f^+=6$.

For completeness, write $C(t)=t(t-1)/2$. In the [three-block bound, Theorem 3 and equation (10)](https://hexagonmath.org/pdf/2612.06735v1), take $i=0,j=1$. The polynomial
$$
 H=2f+(1-w)C(A+B-1)+wC(A-B)
$$
dominates $2f$ since $C$ is nonnegative on integers. On expanding,
$$
 H=1+3A+5B-AB+C(A)+C(B)+w(11-3A-4B).
$$
This is quadratic in the six indicators. Under pairwise independence its mean is
$$
 1+9\alpha+10\beta-6\alpha\beta+3\alpha^2+\beta^2+
 \gamma(11-9\alpha-8\beta)=2760/311.
$$
Thus the ratio is at least $311/230$. The [finite witness](../../lean/GapSixSharp.lean) also exhibits a pairwise independent law attaining $1380/311$.

## 2. Choosing a counterexample

Set $c=230/311$ and $\beta_5=311/416>c$. We use [the five-element theorem, Theorem 1](https://hexagonmath.org/pdf/2612.06735v1#page=2), which gives the same inequality with factor $\beta_5$ on five elements. It applies to smaller sets by adding unused coordinates.

Assume strict failure. Subtracting $f(\varnothing)$ preserves strict failure because the gain on the left from a constant is its full value. A constant alone cannot fail. Rescale to $f(\varnothing)=0$ and $f(N)=1$. We identify a set with its incidence vector $s$ and write $e_s$ for the law concentrated there.

The linear program for $f^{++}(x)$ has variables the masses on the 64 vertices and constraints for total mass, first moments and second moments on distinct indices. It has a feasible product law. Its dual minimizes $q(x)$ among multilinear polynomials
$$
 q(x)=q_0+\sum_i q_i x_i+\sum_{i<j}B_{ij}x_ix_j,\qquad q(s)\ge f(s).
$$
Strong duality gives equality of the two optima. Extend $B$ symmetrically with zero diagonal.

For a law $P$ of mean $x$, put $L=\mathbb E_P f$. Jointly minimize
$$
                   D=q(x)-cL
$$
over $P$, normalized admissible $f$, and majorants $q$. At fixed $P$ the last two variables range over a pointed polyhedron. Indeed $f$ is bounded and any line direction in $q$ would vanish on every vertex. The objective is linear on this polyhedron and bounded below by $-c$ since $q(x)$ is its product-law expectation. Thus a vertex attains the minimum. Taking the least of these finitely many continuous objectives on the compact law simplex gives a global minimum $m<0$. Among minimizing laws maximize $\|x\|^2$, then minimize the number of positive masses.

Every $x_i$ lies strictly between zero and one. Otherwise restriction to the corresponding face and the five-element theorem would give $q(x)\ge\beta_5 L$. Let $\mathcal F$ denote the positive support. For any vertex $s$ put
$$
 h(s)=L+\nabla q(x)\cdot(s-x)/c-f(s).
$$
The derivative toward $e_s$ is $c h(s)\ge0$. Its average under $P$ vanishes, so $h=0$ on $\mathcal F$. Equivalently, with
$$
 M(e_a,e_s)=q_0+\tfrac12\sum_i q_i(a_i+s_i)
  +\tfrac12 a^T B s-\tfrac c2(f(a)+f(s))
$$
extended bilinearly to laws, we have $M(P,P)=D$ and
$$
 M(P,e_s)\ge D,\qquad M(P,e_s)=D\quad(s\in\mathcal F).             \tag{1}
$$

If $s\in\mathcal F$ omits $i$, then $h(s+i)>0$. Otherwise transferring positive mass from $s$ to $s+i$ gives zero derivative and zero quadratic term, and strictly increases $\|x\|^2$. In particular every component of $\nabla q(x)$ is positive by monotonicity and interiority. The function $h$ is supermodular. Its strictly positive increments out of $s$ remain positive on further additions. Thus $\mathcal F$ is an antichain.

For any nonzero signed mass change $d$ on $\mathcal F$ of total zero, put $v=\sum_s d_s s$. Both signs of a small change are possible. By (1),
$$
              D(P+td)=m+t^2 v^T Bv/2.
$$
In fact $v^TBv>0$. For equality with $v\ne0$ one of the two changes increases $\|x\|^2$. For equality with $v=0$ we can continue until a mass vanishes. Both contradict our choice. In particular the rows remain affinely independent on deleting **any** coordinate, since motion on one axis has zero curvature. There are at most six rows.

## 3. Why a sixth row cannot occur

If there are six rows, their difference space has a normal $w$, unique up to scale. Each $w_i$ is nonzero, since the space contains no coordinate axis. Testing positive curvature on $w_j e_i-w_i e_j$, where here the $e_i$ are coordinate vectors, gives $B_{ij}w_iw_j<0$. Pair coefficients are negative within each sign class and positive across them.

**At most one exceptional coordinate.** Suppose all but at most one coordinate lie in a single sign class $J$. Put $r=3/4$, $z_j=\min(x_j,r)$ on $J$ and keep the exceptional marginal, if any. Then $q(z)\le q(x)$ by the positive gradient at $x$ and negative pair coefficients on $J$.

Draw $S\sim P$ and independently $U$ uniform on $[0,1]$. Form a set $R$ by including each $j\in J$ if $U$ is below the threshold $r$ on $j\in S$ or $z_j/[4(1-z_j)]$ otherwise. These choices have means $z_j$. When $z_j\le z_k$, their joint probability is at least $z_j/[4(1-z_k)]\ge z_j z_k$. Indeed for $z_j<r$ condition on $j\in S$, using at least the smaller threshold for $k$ in that case and exactly the smaller threshold for $j$ otherwise. For $z_j=r$ both thresholds are $r$. The second inequality uses $4z_k(1-z_k)\le1$.

For the possible exception $i$ use an independent coin with parameter $s=\min(1,4x_i)$ on $U>r$ and $t=(x_i-s/4)/r$ on $U\le r$. Its mean is $x_i$ and its joint probabilities with $j\in J$ are $tz_j\le x_i z_j$. The coefficient signs now give $\mathbb E q(R)\le q(z)$. On $U\le r$ the output contains $S$ except possibly $i$. By submodularity the unconditional loss from that omission is at most $r x_i(1-t) f(\{i\})$. The other branch contributes at least $s f(\{i\})/4$, which pays for the loss. Indeed $r x_i(1-t)\le x_i$ when $x_i\le1/4$, and equals $x_i(1-x_i)\le1/4$ otherwise. Without an exception no payment is needed. Thus $q(x)\ge rL$, a contradiction.

**At least two coordinates of each sign.** The [six-row lemma](GEOMETRY.md) gives two support rows whose union is $N$. Let $A$ be uniform on them, and draw independent $S\sim P,T\sim A$. Sort the two bits in each coordinate, larger first in one sign class and smaller first in the other, obtaining rows $U,W$. Among the two matchings of bits at a pair of coordinates this maximizes the sum of products within each class and minimizes it across classes. Comparing with the cross matching $S_iT_j+T_iS_j$ and using (1) and the coefficient signs gives, for $L_A=\mathbb E_A f$,
$$
 \begin{aligned}
 2m+c(L+L_A)&\ge\mathbb E[q(U)+q(W)]\\
 &\ge\mathbb E[f(S\cup T)+f(S\cap T)]\\
 &\ge\max(L,L_A)+L/2\ \ge\ (3/4)(L+L_A).
 \end{aligned}
$$
The second line uses majorization and submodularity since sorting preserves the union and intersection. For fixed $S$, the two possible intersections cover $S$, so their scores sum to at least $f(S)$. This contradicts $m<0$.

One support row is excluded by interiority. For two rows, interiority makes them complementary. Write $p,1-p$ for their masses, and $u,v$ for their scores. In the product law each block is thinned independently at its own marginal. On any block, the expected score at a common retention probability is concave in that probability by the nonpositive mixed differences. Replacing each thinning by a choice of the entire block or none therefore only lowers the mean. The resulting mean is at least
$$
     pu+(1-p)v-p(1-p)\min(u,v)\ \ge\ (3/4)L.
$$
Here choosing both blocks scores at least $\max(u,v)$. The product expectation of $q$ is $q(x)$, so two rows cannot give a violation either.

## 4. Labels that always occur together

Group labels with identical columns on $\mathcal F$ into classes, called roles. A support row is a union of roles. Average $q$ and $f$ over permutations within roles. These permutations fix the support pointwise and fix its marginals. The averaged pair is feasible and attains the same minimum at the same law. In particular (1) and the curvature test still apply.

For a set $I$ of roles let $F(I)$ be the score of their union. For role sizes $k_i$ and selected counts $t_i$, replace the score by
$$
 \widetilde f(t)=\sum_I F(I)\prod_{i\in I}\frac{t_i}{k_i}
                                  \prod_{i\notin I}\left(1-\frac{t_i}{k_i}\right).
$$
Holding other counts fixed, the old score had nonincreasing differences in each count. It lies above the chord between its endpoints. Applying this in succession gives $\widetilde f\le f$. The new score is admissible. Its increments within one role are constant with the other counts fixed, and its first and mixed differences between roles are averages of those of $F$, divided by positive sizes. On the support it has the old values. This leaves a global minimizer, so we use $f$ for the new score below.

Let $K$ be the set of roles. In fact
$$
                F(K\setminus\{i\})=F(K)\qquad(i\in K).
$$
If the last increment were $\delta>0$, subtract $\delta t_i/k_i$ from both the score and the majorant. Diminishing returns ensures that the score remains monotone, and it still vanishes at the empty set. The objective drops by $(1-c)\delta$ times the common marginal of this role, which is positive. The new full score cannot vanish, as a nonnegative majorant of the zero score has nonnegative product mean. Scaling back to full score one can only make the negative objective smaller. This contradicts minimality.

For a role of size $k_i\ge2$ the common quadratic coefficient on two of its labels is positive. Otherwise $q$ is concave in the count $t_i$ since its within-role term is a nonpositive multiple of $\binom{t_i}{2}$. Replace it by the chord in that count. This lowers it weakly and preserves majorization since $f$ is affine there. Now replace the whole role by one indicator of the common marginal. The new quadratic has the same product mean as the chord, by affinity and independence from the other coordinates. The collapsed score is admissible by restriction to unions of blocks, and the support law has unchanged expected score. We obtain a violation on at most five labels.

## 5. Bounds for integer arithmetic

From here on rescale both functions by the same positive factor to make $L=1$. This preserves the strict violation, (1) and the curvature inequalities. We need bounds even when a mass is arbitrarily small.

Write $b=\beta_5$. For one coordinate let $p=x_i$, $G=\partial_i q(x)$ and $U=f(\{i\})$. Write $\ell$ for the expected loss on deleting $i$ from $S\sim P$, and $g$ for the expected gain on adjoining it. On the two faces the five-element theorem gives
$$
 \begin{aligned}
 q(x)-pG&\ge b(L-\ell),\\
 q(x)+(1-p)G&\ge b(L+g)+(1-b)U .
 \end{aligned}
$$
On the second face first subtract the constant $U$ from both functions. The other marginals are unchanged in both projected laws. Taking the weighted average eliminates $G$ and yields
$$
 0<(b-c)L-D\le b(1-p)\ell-pb g-p(1-b)U .
$$
We have $\ell\le pU$ by diminishing returns, and $g\ge\max(0,U-L)$ by monotonicity. Positivity thus implies $U>0$ and $1-p>(1-b)/b$. Also $(1-p)U-g\le L$, so the right side is at most $bpL$. In particular
$$
         p>(b-c)/b=1041/96721>1/100,\qquad 1-p>1/100 .
$$
Now $pU\le L$ gives $U<100$. By subadditivity every score is below 600.

Let $X$ have independent coordinates with means $x_i$. Orthogonality of the products of centered coordinates gives the degree-two reproduction formula at each Boolean vertex $s$,
$$
 q(s)=\mathbb E\left[
 q(X)\sum_{|I|\le2}\prod_{i\in I}
           \frac{(X_i-x_i)(s_i-x_i)}{x_i(1-x_i)}\right].
$$
Indeed on any product of at most two distinct centered coordinates only the summand indexed by exactly those coordinates survives. Each factor in the kernel has absolute value at most 100. Since $q(X)\ge0$ and $\mathbb E q(X)<1$, every vertex value is bounded in magnitude by $1+600+150000$. Each coefficient is a signed sum of at most four vertex values. We use the uniform bound $B_*=610000$ on all coefficients and scores.


## 6. Which supports must be checked?

For $r=3,4,5$ rows, each of the six columns is a nonempty proper subset of the $r$ rows. Represent it by its binary mask. Sort the six column masks to remove the effect of permuting labels, allowing repetitions. Then take the lexicographically first sorted tuple under all permutations of rows. We never complement an individual column.

One can generate the canonical tuples by successively adjoining a mask at least as large as the last. Discard noncanonical tuples at every step. This is exhaustive because every prefix of a canonical tuple is canonical. A row permutation making a prefix smaller would also improve the whole tuple, since the first order statistics of the entire sorted image are at most those of the sorted prefix image.

Keep only antichains for which deleting any column leaves affine rank $r-1$ on the rows. This is an exact rational rank test on the differences from the last row. The resulting counts are

| Rows | Orbits before tests | Orbits retained |
| ---: | ---: | ---: |
| 3 | 93 | 33 |
| 4 | 1,461 | 187 |
| 5 | 18,381 | 528 |

As a check on the generation, a permutation with cycles of lengths $\ell_j$ on the **column masks** fixes $[z^6]\prod_j(1-z^{\ell_j})^{-1}$ multisets. Each cycle must have constant multiplicity. Averaging gives the middle column. The [support checker](cover_verify.py) compares the retained tuples themselves with the supplied representatives, including the three-block example of §1.

## 7. Certifying a whole simplex of masses

Fix any of these 748 supports, with first row $a_0$. The following calculation excludes it at a **global** negative minimum. This qualification matters because (1) is used even for directions to rows outside the support.

A certificate starts with the full simplex of masses on the support. A branch bisects a specified edge and replaces one endpoint in each child by the midpoint, using opposite endpoints in the two children. The children cover the parent, as seen by comparing the two barycentric coordinates on that edge. No lower-dimensional boundary needs to be dropped.

In a leaf write the vertices as $w_j/d_j$, with $w_j$ nonnegative integer vectors and $d_j=\sum_a w_{ja}>0$. If $P$ is there, write
$$
                P=\sum_j\lambda_j w_j/d_j,\qquad
                \lambda_j\ge0,\quad\sum_j\lambda_j=1.
$$
Make one block of variables per vertex, the coefficients of $q$ and the role values of $F$ scaled by $\lambda_j/d_j$. Each coefficient or value has magnitude at most $B_*/d_j$. We can forget that the blocks are proportional. Any counterexample in this leaf would furnish such blocks.

The local linear forms below are all nonnegative. Apply them separately in every block.

* At every count vector take $q-\widetilde f$, clearing denominators by $\prod_i k_i$. A common pair coefficient occurs $\binom{t_i}{2}$ times within a role and $t_it_j$ times between roles.
* Use $F(I+i)+F(I+j)-F(I)-F(I+i+j)$ for two distinct absent roles. Set $F(\varnothing)=0$ and identify each value missing just one role with the full value. All score variables are nonnegative.
* Take the within-role pair coefficients for repeated roles.
* For each difference $v$ of two support rows take $\sum_{i<j} B_{ij}v_i v_j$, counting here the original six labels. This is the quadratic coefficient in the curvature test of §2.

Use $M_j$ for $M$ evaluated with the scaled variables of block $j$, and $F_j(a)$ for its scaled score on a whole-role row. Define the shared forms
$$
 R_s=622\sum_{j,a} w_{ja} M_j(e_a,e_s),\qquad
 Z=\sum_{j,a} w_{ja} F_j(a).
$$
They are $622M(P,e_s)$ and $L=1$ on the proposed blocks. The factor $622=2\cdot311$ clears the denominators. The cost $R_{a_0}$ equals $622D$. For every other whole-role row use $R_s-R_{a_0}$. By (1) this is zero on support rows and nonnegative on all other rows. A single multiplier on each such form acts across all the blocks.

The [integer calculation](certificate_verify.py) starts with $T R_{a_0}$ for a positive integer $T$. It subtracts a combination of the local forms and shared differences, and subtracts $m_0 Z$. Only multipliers of shared **equalities** may have either sign. All other multipliers, including $m_0$, are nonnegative. Thus $T R_{a_0}$ is at least $m_0$ plus the residual linear form. The verifier accepts either of two kinds of leaf.

* In an exact identity $T$ is supplied. Every free coefficient in the residual is zero and every coefficient of a nonnegative variable is nonnegative.
* For rounded multipliers $T=10^{16}$. For each residual coefficient $z$ of a free variable in block $j$ charge $\lceil B_*|z|/d_j\rceil$. Charge the same for a negative coefficient of a nonnegative variable. By §5 the residual is at least minus the sum of the charges. Require $m_0$ strictly greater than that sum.

In either case $D\ge0$. The [replay](verify.py) checks the entire support list and both children of every branch using integer arithmetic. This contradicts strict failure and completes the upper bound.

**Simultaneous version.** Fix a law $P$ with marginals $x$. There is a single pairwise independent law $Q$ at $x$ with $\mathbb E_Q f\ge c\,\mathbb E_P f$ for every admissible $f$. Indeed the result gives $\min_f\max_Q(\mathbb E_Q f-c\,\mathbb E_P f)\ge0$ on the compact convex set of admissible scores with empty value zero and full value one. The feasible laws also form a nonempty compact convex set and the payoff is linear in the score and affine in the law. Minimax interchanges the extrema. Rescaling and restoring the constant gives the assertion. Here $Q$ may depend on $P$.


The [equality proof](EQUALITY.md) determines all cases in which the bound is attained with positive expected score.
