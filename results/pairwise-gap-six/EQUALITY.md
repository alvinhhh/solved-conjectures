# Equality in the six-element bound

This supplement uses the bound and notation of [the six-element proof](PROOF.md), including its [six-row lemma](GEOMETRY.md). Write $c=230/311$, $b=311/416$. We use the strict rounded exclusions on the 747 supports other than the partition of sizes $3,2,1$. An exact nonnegative certificate for the remaining support alone does not settle equality.

## Statement

Write $X,Y,\{z\}$ for a partition of sizes $3,2,1$, and $A,B,w$ for the respective counts of a set. Put
$$
 F=1-(1-w)(1-A/3)(1-B/2),\qquad
 O=(99e_X+95e_Y+117e_{\{z\}})/311.
$$
Here $e_S$ denotes a unit mass. Write $p$ for the mean of $O$.

**Theorem.** For any admissible score and law with $L=E_P f>0$,
$$
 f^{++}(x_P)=cL
 \quad\Longleftrightarrow\quad
 (P,f)=(O,\lambda F)
$$
up to relabelling, with $\lambda>0$. Thus all equality marginals are the permutations of $(99,99,99,95,95,117)/311$. For each there is just one normalized score, and just one law attaining its unrestricted maximum. There are $6!/(3!2!)=60$ labelled cases up to positive scaling. This does not assert uniqueness of the pairwise independent optimizer.

The reverse implication is the sharp example. For the forward implication normalize $f(N)=1$. The six-element bound applied after subtracting the empty value gives $f(\varnothing)=0$. By LP duality pick **any** optimal quadratic majorant $q$. Then
$$
 D(R)=q(x_R)-cE_R f\ge0\quad\text{for every law }R,\qquad D(P)=0.
$$
Conversely every such zero with positive expectation gives equality since $q(x_R)\ge f^{++}(x_R)\ge c f^+(x_R)\ge cE_Rf$. In particular, for the ratio problem any unrestricted optimizer can be used as $P$.

## 1. Equality on the three-block face

Assume the six-element bound. Put $c=230/311$ and let $P$ select one of
$U=\{1,2,3\}$, $V=\{4,5\}$, $W=\{6\}$ with masses $a,b,g$.
Write $x$ for its marginals. Suppose an admissible score $f$ and a multilinear
quadratic majorant $q$ satisfy
$$
q(x)=c\,\mathbb E_P f>0.
$$
Then $(a,b,g)=(99,95,117)/311$ and for some $\lambda>0$,
$$
f=\lambda f_0,\qquad q=\lambda H/2,
\qquad f_0=6-(1-w)(3-A)(2-B),
$$
where $A,B,w$ count the selected elements in $U,V,W$ and $H$ is the
quadratic of §1 of the main proof. These identities give equality by that calculation. Strong duality
therefore gives the same classification for tight pairs, with a unique
optimal multilinear dual. The polynomial representation on the Boolean cube
is understood modulo $z_i^2-z_i$.

### Applying the seven identities

The five-element bound excludes zero masses. Subtracting the empty score
from both functions would lower the gap by $(1-c)f(\varnothing)$, so this
score is zero. Scale both functions to $f(N)=6$. As the gap is globally
nonnegative, stationarity on the support and nonnegative curvature in each
support direction hold without a tie rule.

Average within the three blocks to obtain $\bar f,\bar q$, and take the chord
interpolation $\widetilde f$ of §4, retaining the whole-block scores. In this section $F$ denotes the score on unions of blocks in §4 of the main proof.
This still gives equality at $P$. Every two-block union has value 6. Indeed,
a positive last increment $\delta$ for a block of size $k$ would allow
subtracting $\delta t/k$ in its selected count $t$ from both $\widetilde f$
and $\bar q$, preserving admissibility and majorization and strictly lowering
the gap. The two repeated-block coefficients of $\bar q$ are positive by
the chord collapse of §4, since the resulting five-element bound would be
strict at this positive expectation.

Use the exact identities in the tree for $(7,24,32)$. In any leaf containing
$P$, call a vertex active if its barycentric weight is positive. Shared support differences vanish by stationarity.
All other shared differences have nonnegative multipliers and values.
The residual and the normalization term in the exact identity are nonnegative.
Since the cost vanishes, every local form with positive multiplier at an
active vertex vanishes on the unscaled variables. In each of the 21 vertex blocks, the local forms with
zero-based indices $25,27,29$ have positive multipliers. They are the three
differences $6-F(\{i\})$ in some order. Thus each whole block scores 6,
$\widetilde f=f_0$ and
$$
                      \bar q\ge \bar f\ge f_0.
$$

For each active vertex take the counts with positive multipliers among
local forms $0,\ldots,23$ in lexicographic order. At these counts
$\bar q=f_0$. With $C(t)=t(t-1)/2$, the augmented rows for these equations are
$$
 (1,A,B,w,C(A),C(B),AB,Aw,Bw\mid f_0).
$$
The following integer rank checks include boundary points.

* In leaf $1010$ (children numbered from zero), the vertices are proportional
  to $(2,1,1),(1,1,0),(1,1,2)$. Each vertex separately gives rank 9 with
  solution $\bar q=H/2$.
* In each other leaf, the equations from any two vertices are inconsistent.
  Of the 18 pairs, 14 give coefficient and augmented ranks $(9,10)$ and
  four give $(8,9)$. Thus $P$ can only be a single vertex there. Every such
  vertex with three positive masses also belongs to leaf $1010$. At such a vertex use the identity of leaf $1010$ with unit barycentric weight at that vertex.

The [integer checker](certificate_verify.py) replays the seven identities and verifies these multipliers, vertices, ranks and solutions as part of `python3 -IB verify.py`.

Consequently $\bar q=H/2$. On substituting $g=1-a-b$ its doubled mean is
$$
 H(x)=12-11a-9b+12a^2+11ab+9b^2.
$$
As $\mathbb E_P f=6$, stationarity gives $24a+11b=11$ and $11a+18b=9$.
The determinant is 311, yielding the claimed masses.

### Removing the averaging

On $w=1$, monotonicity gives $f=6$. At counts $A-B=0,1$ there, $H/2=6$,
so $q=6$ on each set of those counts. Write $i,i'$ for distinct elements
of $U$ and $j,j'$ for distinct elements of $V$. With $W$ implicitly present,
the contacts at $\varnothing,i,ij,ii'j,ii'jj'$ determine the coefficients of
this slice. The constant is 6 and the linear coefficients on $U$ vanish.
If the linear coefficient at $j$ is $d_j$, the $ij$ coefficient is $-d_j$
and the $ii'$ coefficient is $d_j$. Thus both $d_j$ equal some $d$, and
the $jj'$ coefficient is $d$. These pair coefficients persist on $w=0$.
Averaging gives $d=1/2$ and $q(\varnothing)=1/2$.

On $w=0$ the sandwich is tight for $A+B=1,2$, hence $q=f$ on every
singleton and pair there. Put $u_i=f(i)$ and $v_j=f(j)$. The singleton
averages give $\sum_i u_i=\sum_j v_j=6$, and the coefficients just found
give $f(ij)=u_i+v_j-1$. Diminishing returns yields
$$
 6=f(U\cup\{j\})\le v_j+\sum_i(u_i-1)=v_j+3,\qquad
 6=f(\{i\}\cup V)\le u_i+\sum_j(v_j-1)=u_i+4.
$$
The sums force $v_j=3$ and $u_i=2$. All coefficients of $q$ on both
slices are now fixed, so $q=H/2$. Starting with either no element or one
element of $V$, the increments along any ordering of $U$ are bounded above
by 2 or 1 respectively. Their sums attain these bounds, so each increment
attains its bound. With all of $V$ the score is already 6. This proves
$f=f_0$ on every set.

### Isolation of the law

At the stated marginals put $T(s)=2A+3B+6w$. Then
$622\nabla q(x)\cdot s=295T(s)$ in the normalization above. The first
derivative of the gap toward $e_s$, multiplied by 622, is
$$
165(6-f_0(s))+295(T(s)-f_0(s)).
$$
Both terms are nonnegative, and simultaneous vanishing requires
$T=f_0=6$, precisely the three whole blocks. A segment of equality laws
through $P$ with the same score and majorant must stay on those blocks,
where the displayed quadratic is strictly convex. Also any law with these
marginals attaining the maximum score has $\mathbb E T=\mathbb E f_0=6$,
so it is supported on the same three blocks and must be $P$.

Returning to the normalization $f(N)=1$, the three singleton scores $1/3,1/2,1$ determine the blocks. For each fixed normalized score there is thus at most one equality law of the displayed type. In the remaining argument $b$ again denotes $311/416$.

## 2. Excluding a missed law without moving its majorant

Suppose a positive equality law outside the conclusion exists. Fix its normalized score and one optimal majorant. Among **unclassified** positive zeros of this same $D$, choose a law of smallest support size, breaking ties by the largest **unweighted** sum of the cardinalities of its support sets. These are finite choices of integers. Denote the law by $P$, its support by $\mathcal F$, and its mean by $x$. Write $L=E_P f$ for its expectation. All first-order and curvature arguments below refer to this law. No extremum over a nonclosed set of marginals is required.

Interiority follows from $b>c$ by restricting to a face. As in §2 of the main proof,
$$
 h(S)=L+\nabla q(x)\cdot(S-x)/c-f(S)
$$
is nonnegative everywhere, zero on the support and supermodular. In fact the empty set is never in the support of a positive equality law. To see this, let $p_i=x_i$, $U_i=f(\{i\})$, $G_i=\partial_iq(x)$. The deletion face of §5 gives
$$
 p_iG_i\le bp_iU_i-(b-c)L<cp_iU_i,
$$
where strictness follows from $p_iU_i\le f^{++}(x)=cL<L$. Thus $h(\{i\})<h(\varnothing)$. The addition face also gives $(1-p_i)G_i\ge(b-c)L>0$, so all singleton scores are positive. Every law supported on $\mathcal F$ therefore has positive expectation.

For a nonzero signed change $d$ on the support with total zero and mean change $v$, stationarity gives
$$
 D(P+td)=t^2 v^TBv/2
$$
throughout the feasible interval, where $B$ now denotes the Hessian of $q$. Negative curvature is impossible. At zero curvature both endpoints would be positive equality laws with smaller supports, using exactly the same score and majorant. Both would have to be classified. By the singleton scores they would have the same partition and thus the same three masses, contradicting distinctness of the endpoints. This also treats $v=0$. Hence curvature is strictly positive, giving the deletion rank tests and at most six rows.

Comparable support sets $S\subsetneq T$ cannot differ by one label, since that would give zero curvature. If they differ by at least two, supermodularity and nonnegativity give $h(S+i)=0$ for every $i\in T\setminus S$. Indeed the increments at $S$ are nonnegative and their sum is at most $h(T)-h(S)=0$. Move the entire mass of $S$ to $S+i$. The derivative vanishes and the mean moves on a coordinate axis, so the quadratic term vanishes too. The new law is a positive zero with the same support size, since an adjacent row was impossible. Its unweighted sum of sizes increases. It still contains the comparable pair $S+i,T$, so it cannot be one of the classified laws. This contradicts the tie rule. Thus the support is an antichain.

## 3. Applying the strict exclusions at zero

The preceding properties suffice for the main proof. For clarity the changes at zero are as follows.

* The six-row arguments use positive gradient, strict curvature, the antichain and stationarity. Their bounds contradict $c<3/4$ and $L>0$ even at $m=0$. The same strict gap excludes two rows, and interiority excludes one.
* Average within identical columns and interpolate the score as in §4 **only to test this support**. The law and its expectation are unchanged. The averaged majorant has unchanged curvature on support differences since each permutation fixes those differences. Stationarity for the modified pair follows afresh from nonnegativity of the six-element bound and equality at this law. No tie rule for the modified score is needed.
* A positive final role increment could be subtracted from both functions as in §4, giving strictly negative objective, impossible without any rescaling. A nonpositive repeated-role coefficient would allow the chord collapse and give $cL\ge bL$, also impossible.
* The §5 bounds apply with $D=0$ because $(b-c)L>0$. In the marginal lower bound one may use $p_i\ge(b-c)/b>1/100$. After normalizing $L=1$, the product expectation of the majorant is $c<1$. Thus the same residual charges apply. Each rounded leaf gives strictly positive objective by the strict charge test.

Only the partition support remains. Section 1 applied to the original score and majorant classifies this very law, a contradiction. This proves the claim.

## Which pairwise independent laws attain the optimum?

At the sharp marginals the pairwise independent optimizers are exactly the laws with the required one- and two-point moments supported on the sets with

* $w=0$ and $A+B\in\{1,2\}$, or
* $w=1$ and $A-B\in\{0,1\}$.

Indeed these are the zeros of $H/2-f_0$ in §1 of the main proof. The mean of the majorant is fixed by the moments. Its nonnegative slack has mean zero precisely on laws supported at its zeros.
