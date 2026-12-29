# Ten finite balanced comparisons

Every draw is an independent triple of the same law $y$ on seven coupons. For a fixed triple $A$ put
$$
 s_A=\Pr(0<|X\cap A|<3),\qquad v_A=1-\tfrac13\mathbb E|X\cap A|.
$$
For disjoint pairs $P,Q$ put
$$
 S=\Pr(|X\cap P|=1)+\Pr(|X\cap Q|=1),\qquad h=\tfrac14\mathbb E|X\cap(P\cup Q)|.
$$
Let $F_k(y)$ denote failure to cover by draw $k$. Define $U=7/4$ and $B_k=5-3(3/4)^k-4(1/4)^k$. The partition law at $x=3/7$ has failure probability $B_k/U^k$ for $k\ge1$.

**Proposition.** Suppose $7s_A\ge2v_A$ for every triple. Then $U^k F_k(y)>B_k$ for $k=3,4$. If also $S\ge1/16$ and $h+S/2\ge16/35$ for every two disjoint pairs, the same strict inequality holds for $5\le k\le12$.

The proof uses [common.py](common.py) and the ten data files `common3.json` through `common12.json`. Run `python3 -IB common.py` with Python 3.10 or later. The verification uses integer arithmetic and rational numbers. The data supply coefficients for an explicit polynomial identity with a positive remainder.

## Reducing the degree

Put mass $\mu(M)=U y_{M^c}$ on each omitted four-set $M$. Write $r_A$ for the mass of $M\supseteq A$. Put $p_i=r_{\{i\}}$ so $\sum p_i=7$. Let
$$
 L(f)=\sum_{1\le |A|\le4}(-1)^{|A|+1} f(r_A).
$$
In particular $L(x^k)$ is the product mass of a common omission. Thus $L(x^k)=U^k F_k(y)$.

**Lemma.** For every convex nondecreasing real function $h$ on $[0,U]$,
$$
 L(xh(x))\ \ge\ \int \max_{i\in M} h(p_i)\,d\mu(M)
 \ \ge\ U h(1).
$$
No sign condition on $h$ is needed.

Indeed, interchange the sum and the integral over one draw. In the alternating sum over the subsets of a fixed $M$, number its points from one to four so $p_1$ is largest. After subtracting $h(p_1)$, the remainder equals
$$
 \sum_{i=2}^4 a_i-\sum_{2\le i<j\le4} b_{ij}
        +h(r_{234})-h(r_{1234}),
\quad
 a_i=h(p_i)-h(r_{1i}),\quad b_{ij}=h(r_{ij})-h(r_{1ij}).
$$
One has $r_{ij}\le p_i$ and $r_{ij}-r_{1ij}\le p_i-r_{1i}$. By convexity and monotonicity $b_{ij}\le a_i$, likewise $b_{ij}\le a_j$. Each $a_i$ occurs twice in the three resulting bounds $(a_i+a_j)/2$, proving the first inequality. For the second use the mean of $h(p_i)$ over $i\in M$, then Jensen with masses $p_i/7$. The mean argument $\sum_i p_i^2/7$ is at least one.

### Truncation

Let $k\ge3$, $D\ge2$, $n=k-1$ and $C_j(x)=T_j(2x-1)$ with $T_j$ the ordinary Chebyshev polynomial. The exact expansion is
$$
 x^n=\sum_{j=0}^n c_j C_j(x),\qquad c_j=4^{-n}(2-1_{j=0})\binom{2n}{n-j}.
$$
It follows by expanding $\cos^{2n}(\theta/2)$ in cosines and using polynomial identity. Set $P=\sum_{j<D} c_j C_j$, $E=\sum_{j\ge D} c_j$. Define $h$ to be zero on $[0,1]$ and $x^n-P(x)-E$ above one. This is convex nondecreasing since $T_j(1+t)$ has nonnegative coefficients in $t$ (the Chebyshev differential equation gives $[t^{i+1}]T_j(1+t)=(j^2-i^2)[t^i]T_j(1+t)/((i+1)(2i+1))$). The residual $x^n-P(x)-h(x)$ is bounded by $E$ in absolute value everywhere, so
$$
 L(x^k)\ge L(x P(x))-\tfrac{105}{4}E.
$$
Here $\sum_A r_A=(2^4-1)U=105/4$. The convention $c_j=0$ for $j>n$ applies throughout. In particular this reduction is exact when $k\le D$.

## Certifying the reduced inequalities

We use degree $D=4$ for $k=3,4$, degree $6$ for $k=5,\ldots,8$ and degree $7$ for $k=9,\ldots,12$. Write $xP(x)=\sum_{i=1}^D p_i' x^i$. For a word $w=(T_1,\ldots,T_D)$ of drawn triples let $N_A(w)$ count the positions avoiding $A$, and $y_w=\prod_j y_{T_j}$. Put
$$
 R(w)=\sum_{i=1}^D\frac{p_i' U^i}{\binom Di}
 \sum_{1\le |A|\le4}(-1)^{|A|+1}\binom{N_A(w)}i
 -\frac{105}{4}E-B_k.
$$
For independent positions of law $y$, the expected value of $\binom{N_A}i/\binom Di$ is $(r_A/U)^i$. Hence $\sum_w R(w)y_w$ is a lower bound on $U^k F_k(y)-B_k$. This expression is invariant under relabeling points or permuting word positions.

Each certificate gives the following nonnegative degree-$D$ polynomial, before averaging over symmetries.
$$
 Q(y)=\frac{\gamma}{d^2}
 \left[
 \sum_{(u,V)} y_u\sum_{a\in V}\Big(\sum_T a_T y_T\Big)^2
 +\sum_{(v,m,c)} c\,y_v\,\ell_m(y)
 \right].
$$
Here $d$ is the positive integer `scale` field, and $\gamma=U^k$ for $D=4$ and $1$ otherwise. A prefix $u$ has length $D-2$ and a prefix $v$ length $D-1$. The `matrices` entries give the index of $u$ and the rows $V$ of signed integers. Pad each row on the left with zeros to length 35. The `cuts` entries give the index of $v$, a linear form index $m$, and a nonnegative integer $c$. The following list specifies the linear forms.

* $21s_A-6v_A$ for every $A$. The coefficients for $|X\cap A|=0,1,2,3$ are $-6,17,19,0$.
* For $D>4$, also $16S-1$ and $140h+70S-64$ for each unordered disjoint pair of pairs. Constants multiply $\sum_T y_T=1$.

All these forms are nonnegative under the corresponding hypotheses. The hypotheses hold under every permutation of the seven points. Thus the average of $Q$ under those permutations is also nonnegative.

## Checking the identity

The verifier groups words up to permutations of positions and of the seven points. It uses binary masks from 1 through 127 in increasing order, restricted to the desired subset size. Masks of size three order the coordinates of each row and the first 35 forms. It then takes the disjoint pairs in lexicographic order of their two increasing masks, the split form first. All indices start at zero.

For each length, extend the preceding list of representatives by each possible final triple, in that order. Keep the first word encountered for each orbit. The empty prefix has weight one. An extension contributes its prefix weight to the new orbit because a point permutation to the prefix representative bijects the 35 possible appended triples. The resulting weights count **ordered labeled words**, totaling $35^D$.

For completeness, the orbit test regards the incidence matrix as $D$ rows and seven columns. Sort rows by the multiset of the three point degrees in that row and then by the multiset of intersection sizes with every row. Both tags are invariant. Among permutations within tied rows take the least sorted list of binary column masks. Equivalent words have the same minimum. Conversely, equality gives permutations aligning all entries. When appending two letters to a prefix, the code carries the second letter by the point permutation used after appending the first. It checks that this permutation takes the intermediate word to its representative up to row order.

For an orbit $\mathcal O$ of weight $w_{\mathcal O}$ let $C_{\mathcal O}$ be the sum of the ordered coefficients of $Qd^2/\gamma$ on that orbit. To compute it, append the two indices of each square term to $u$, with multiplicity two for unequal indices, or append a single index of the linear form to $v$. Averaging $Q$ over points and averaging its coefficient array over positions gives the constant coefficient $\gamma C_{\mathcal O}/(d^2 w_{\mathcal O})$ on this orbit. The latter averaging does not change the polynomial because the variables commute.

The verifier checks that every orbit has
$$
 R(w)-\gamma C_{\mathcal O}/(d^2 w_{\mathcal O})>0.
$$
The orbit counts for lengths zero through seven are $1,1,4,14,62,272,1307,6178$. Since the $y_w$ are nonnegative and sum to one, the minimum of the checked differences is a strictly positive lower bound for the desired gap, including laws on the boundary of the simplex. The program prints this minimum as a fraction for each $k$.
