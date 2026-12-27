# Minimum integer representations for three voter types

**Theorem.** Every weighted game with at most three equivalence classes admits an integer representation preserving types whose weights are coordinatewise at most the weights of every other integer representation preserving types. The integer quota at these weights is unique.

This answers [Freixas and Kurz, §6, pp. 26–27](https://arxiv.org/pdf/1103.0868v2#page=26). We use [their Definitions 2.10–2.14](https://arxiv.org/pdf/1103.0868v2#page=7). All weights are nonnegative. Voters in one equivalence class receive equal weights. We minimize those weights simultaneously. Minimizing any strictly positive linear combination, in particular the total weight with multiplicities, therefore has a unique solution. For three types this also gives the bound in [Conjecture 3.8](https://arxiv.org/pdf/1103.0868v2#page=14). Allowing distinct weights within one class gives a different optimization problem.

The proof starts with the margin-one real optimum. When it is fractional, one tight side has a single profile. Three profiles on the other side give an empty lattice tetrahedron. Its residue classes determine which integer candidates to test. The decisive restrictions on those candidates come from the entire **box** of available profiles.

## The real problem

A type profile records the number of voters present from each class. Write $\mathcal B=\prod_{i=1}^m\{0,\ldots,n_i\}$ for the profile box, with $n_i>0$, and $\mathcal W,\mathcal L$ for its winning and losing profiles. Both sets are nonempty. We first work with non-null types. Put
$$
 P=\{w\in\mathbb R^m:(u-v)\cdot w\ge1
       \text{ for all }u\in\mathcal W,\ v\in\mathcal L\}.
$$
This region is nonempty. Average any representing weights over permutations within types and rescale by the positive gap. A pivotal addition in each class gives $w_i\ge1$. Feasible quotas for $w$ form the interval
$$
 [1+\max_{v\in\mathcal L}v\cdot w,\ \min_{u\in\mathcal W}u\cdot w].
$$
Thus every integer point of $P$ gives an integer representation. A real minimum of a strictly positive linear objective exists by compactness of bounded sublevel sets. Its score gap is exactly one, since otherwise scaling down improves the objective. Call the two endpoint layers of profiles **tight**, of scores $q$ and $q-1$.

Under the real relaxation (6) of Freixas and Kurz one also orders the types with successive weights differing by at least one. This follows here from the pivotal exchanges witnessing strict desirability. Conversely those order constraints make their shift-extreme inequalities sufficient for all profiles.

## A rank argument

For $m=2$ or $3$, there is a unique real optimizer for every strictly positive linear objective, and it is the same optimizer for all such objectives.

Take a point $w$ in the relative interior of an optimal face. The active differences are exactly the differences of pairs of tight profiles of opposite outcomes, winner first. By linear programming duality, the objective vector is a nonnegative linear combination of these differences. Divide by the sum of the coefficients to get a convex combination $p$ with all entries strictly positive. Since $w_i\ge1$ and $p\cdot w=1$, every entry of $p$ is strictly less than one.

The active differences cannot span a line, since they would all coincide and $p$ would be integral. This suffices in dimension two. In dimension three suppose their rank is two. They lie on one affine line, the intersection of their linear span with the plane of score one. Each tight set therefore lies on a line parallel to a common primitive integer direction $U$ and contains every integer step in its segment. At least one segment has positive length. If necessary reflect the box by $x\mapsto n-x$ and exchange winning and losing to make the winning segment nontrivial. The set of differences is unchanged.

We may choose consecutive tight winners $W_0,W_1$ and one tight loser $V$ with
$$
 p=D+\theta U,\qquad D=W_0-V,\quad U=W_1-W_0,\quad 0<\theta<1.
$$
Indeed, for segments of lengths $a\ge1$ and $b\ge0$ in primitive steps, the difference indices range from $-b$ to $a$, and each successive pair is realized with a common loser. The vector $p$ is nonintegral in each coordinate, so no entry of $U$ vanishes.

As $U\cdot w=0$, there are both positive and negative entries. Choose $i$ minimizing $D_i/U_i$ among the positive entries of $U$, and $j$ maximizing $D_j/U_j$ among the negative entries. The first ratios are all greater than $-\theta$, the second all smaller. Using $D\cdot w=1$ gives
$$
 U_i=\sum_k(U_iD_k-D_iU_k)w_k,\qquad
 -U_j=\sum_k(D_jU_k-U_jD_k)w_k.
$$
In both sums the coefficients are nonnegative integers. In the first sum they are positive on the negative part of $U$, and conversely in the second. In particular $U_i\ge w_j$ and $-U_j\ge w_i$.

Place $0,w_i,\ldots,\lfloor w_j\rfloor w_i$ modulo $w_j$ on a circle of circumference $w_j$. Some pair has cyclic distance at most $w_j/(\lfloor w_j\rfloor+1)<1$. Taking the nearest multiple gives integers
$$
 |kw_i-hw_j|<1,\qquad 1\le k\le\lfloor w_j\rfloor,\quad 0\le h\le\lceil w_i\rceil.
$$
Thus $k\le U_i$ and $h\le -U_j$. The points $W_0+(ke_i-he_j)$ and $W_1-(ke_i-he_j)$ are in the box, coordinatewise between the two winners. Their scores are $q\pm(kw_i-hw_j)$. As no score lies strictly between $q-1$ and $q$, both points are tight winners. Their construction contradicts the common line direction, which has three nonzero coordinates.

This proves full rank. Each optimal face is a vertex. Along any segment of strictly positive objectives the vertex therefore stays fixed, since a change among the finitely many vertices would entail a tie. Taking limits toward the coordinate objectives gives a simultaneous least real weight vector $w$. Its entries are rational by full rank. When $w$ is integral, the theorem follows with its unique integer quota.

## The fractional case has a singleton tight side

Let $d>1$ be the least common denominator of $w$. Put $N=dw$. This is a primitive integer vector. The gcd of its entries divides $d$ by any tight difference, and is coprime to $d$ by minimality. Thus the scores on the whole integer lattice form $(1/d)\mathbb Z$.

First consider two dimensions. Full rank provides two consecutive tight profiles on one side and a tight profile on the other. After reflection and translation these are two winners $M_1,M_2$ of score one and the losing origin. The edge difference generates the kernel of $N$ over the integers. Choose a lattice point $Y$ with score $1/d$. The rows $M_1,M_2$ span the integer lattice of integral scores, because subtracting an integer multiple of $M_1$ from such a profile leaves a multiple of the edge. Reduce the two coefficients of $Y$ modulo one. They sum to at least $1+1/d$, since a sum $1/d$ would put a forbidden profile in the triangle with vertices $0,M_1,M_2$. The corresponding sum for $-Y$ is at least $1+(d-1)/d$. This is impossible, as the total for the two signs is at most two. For one non-null class, weight one suffices.

Return to dimension three. Suppose both tight sets contain segments. Their combined directions span the perpendicular plane to $w$ by full rank. We can choose a winning segment $[A,A+U]$ and a losing segment $[B,B+V]$ with integer endpoints and independent directions. Put $K=\operatorname{conv}(A,A+U,B,B+V)$. Project onto the last two coordinates. The projected $U,V$ are independent since $w_1>0$.

**Covering fact.** Modulo integer translates by these two projected directions, the projections of $K$ and $A+B-K$ cover the plane.

Translate the projected $A$ to zero and take the projected $U,V$ as coordinate vectors. Write the new $B$ as $(s,t)$. On the two coordinate circles modulo one take closed arcs
$$
 I_\lambda=[\lambda s,\lambda s+1-\lambda],\qquad
 J_\lambda=[\lambda t,\lambda t+\lambda],\qquad 0\le\lambda\le1,
$$
and their closed complements in the sense of opposite arcs
$$
 I'_\lambda=[\lambda s-\lambda,\lambda s],\qquad
 J'_\lambda=[\lambda t-(1-\lambda),\lambda t].
$$
An arc of length zero is one point and an arc of length one is the whole circle. The rectangle $I_\lambda\times J_\lambda$ is obtained by mixing the segments with coefficients $1-\lambda,\lambda$. Its reflected counterpart $I'_\lambda\times J'_\lambda$ comes from mixing with reversed coefficients and reflecting by $B$. If a point $(x,y)$ were missed, then for every $\lambda$ exactly one of
$$
 (x,y)\in I_\lambda\times J'_\lambda,\qquad
 (x,y)\in I'_\lambda\times J_\lambda
$$
would hold. These alternatives are disjoint closed conditions on $[0,1]$, one holding at zero and the other at one. This is impossible.

Apply the fact to the projection of an integer point of score $q-1/d$. Translating by integer multiples of $U,V$ and possibly reflecting by $z\mapsto A+B-z$ produces an integer point $Y$ of score $q-1/d$ or $q-1+1/d$ projecting into the projection of $K$. Some $Y+\lambda e_1\in K$ has score in $[q-1,q]$, so $|\lambda|<1$ since $w_1\ge1$. All box endpoints are integral. Thus $Y$ itself is in the box, a contradiction.

It follows that one tight side consists of a single point and the other contains three noncollinear points.

## Passing to the lattice calculation

If necessary reflect the box and exchange outcomes to put the singleton on the losing side. Translate this tight loser to the origin. The box is still a product of integral intervals and contains zero. Now each loser has score at most zero and each winner has score at least one. The difference constraints on every weight vector are unchanged. In particular every feasible integer vector must give **every winner score at least one**, even if its own translated quota exceeds one.

Choose a positive objective vector $c$ outside the spans of pairs of tight winners. It belongs to the cone of tight winners by optimality. Triangulate their convex hull using every lattice point, all of which are tight winners. Choose a triangle with rows $M_1,M_2,M_3$ whose cone contains $c$. The three coefficients expressing $c$ in this basis are positive. The edge differences form a basis for the lattice perpendicular to $N$. Indeed, otherwise their half-open parallelogram would contain a nonzero lattice point relative to its origin, and that point or its reflection in the center would give an extra lattice point in the triangle.

It follows that the row lattice of $M$ consists of all integral profiles of integral score. Its index and $|\det M|$ are both $d$. With the columns $C_i$ of $M^{-1}$ we have $w=\sum_i C_i$ and $c\cdot C_i>0$.

The [lattice argument](LATTICE.md) gives all required sign comparisons and reduces the proof to three cases.

1. At $d=2$ the [half-integral argument](HALF.md) compares three candidates and corrects failures on the rest of the box.
2. For $d\ge3$ with residues $(-1,1,1)$ up to permutation, the [unit-residue argument](UNIT.md) gives the least feasible vector. This includes $d=3,4,6$.
3. In all other cases the [Farey calculation](FAREY.md) gives two comparable separators and proves that every feasible vector dominates one of them.

Each selected vector separates with translated quota one, with some tight winner still scoring one. Thus its integer quota is forced by that winner and zero. Undoing the translation and any reflection preserves both coordinatewise leastness and a gap exactly one. In original coordinates the quota is $1+\max_{v\in\mathcal L}v\cdot w_{\min}$. It is also the smallest possible integer quota, since the original losing profiles have nonnegative coordinates.

Null voters can be deleted and restored with zero weight. Any competing representation restricts to one of the reduced game by setting the number of present null voters to zero. The least weights and their forced quota therefore extend to all games in the theorem.
