# A finite test for all refinement factors

[Statement and sources](README.md) · [Six cells and the lower-bound family](GRID.md) · [Exact checks](library_check.py)

Fix $k\ge1$ and a law of **mean one**. Let $x_t=k\Pr(kS-1=t)$ for $0\le t\le2k-2$, on the sum grid $S\in\{1/k,\ldots,(2k-1)/k\}$. A refinement factor $m\ge1$ permits distinct interior thresholds at multiples of $1/(km)$. Say it **rejects** if some such joint-tail test is strictly violated.

**Theorem.** For each $k$ there is an effectively computable finite list, independent of both $m$ and the real masses, deciding rejection at every $m$. On each parity the rejecting factors form an upper interval, possibly empty. Beyond an explicit cutoff every test on the list has the form

$$
 m(\langle x,v\rangle-c)>b,\qquad b\ge0,
$$

with integer $v,c,b$ depending only on $k$, the list entry and the parity. Thus the exact first refinement follows from a bounded prefix and finitely many divisions. This is a formula with exact comparisons for real masses and an algorithm for rational inputs. The bound below is very large. For $k=1$ the only law is the attainable point mass at one and no test rejects, even though $v_0$ can be positive when $m>1$.

By the grid and staircase equivalence of [Chaudhary–Khandelwal, §§3–4](https://arxiv.org/pdf/2610.24197v2#page=8), rejection means there is an integer staircase $u$ on $0,\ldots,km-1$ starting at zero, with increments zero or one, and nonnegative integers $v_0,\ldots,v_{2k-2}$ such that

$$
v_t\le u_i+u_j\quad(i+j+1=(t+1)m),\qquad m\langle x,v\rangle>2\sum_i u_i.
$$

The exact minimum on each antidiagonal may be replaced by any lower bound since all masses are nonnegative.

## Pairing the layers

Write $h=\lfloor(m-1)/2\rfloor$. For $r=0,\ldots,h$ and $0\le i<k$ set
$X_i(r)=u_{im+r}$ and $Y_i(r)=u_{im+m-1-r}$. Thus $X$ and $-Y$ increase by zero or one per step. The constraints are exactly $X_i(r)+Y_j(r)\ge v_{i+j}$ for all $i,j,r$. Indeed the two fine residues have sum $m-1$ and the coarse indices sum to $t$. The reversed layer just interchanges $i,j$.

Write $A=X(0), B=Y(0), C=X(h), D=Y(h)$ and $z=(A,B,C,D,v)$. The endpoint constraints are

- all entries are nonnegative integers, $A_0=0$,
- $A_i+B_j\ge v_{i+j}$ and $C_i+D_j\ge v_{i+j}$,
- $0\le C-A,B-D\le h$ componentwise,
- $0\le A_{i+1}-B_i\le1$ for $i<k-1$,
- $0\le D-C\le1$ componentwise, with $D=C$ for odd $m$.

These account for the seams and the center. When $m=1,2$ we have $h=0$, so $C=A$ and $D=B$ are forced. At level $r$ use the boxes

$$
 \max(A,C-(h-r))\le X\le\min(A+r,C),\qquad
 \max(D,B-r)\le Y\le\min(B,D+h-r).
$$

Call their lower bounds $\ell,g$ and their upper bounds $U,V$. Put $F_r$ equal to the minimum of $\sum_i(X_i+Y_i)$ on integer points of these boxes satisfying the layer inequalities. The boxes are nonempty. Importantly,

$$
 U_i+g_j\ge v_{i+j},\qquad \ell_i+V_j\ge v_{i+j}.
$$

For instance if $U_i=A_i+r$ use $g_j\ge B_j-r$, and if $U_i=C_i$ use $g_j\ge D_j$. The second inequality follows the same way from the two endpoint constraints. Thus there is a feasible point, and clipping an optimum without upper bounds at $U,V$ preserves every inequality. This justifies dropping upper bounds in the cost calculation.

**The independent minima fit together.** In coordinates $(X,-Y)$ the layer inequalities are difference constraints. Their solution set is closed under coordinatewise minimum and maximum. For a fixed box, the feasible set is finite, and the linear objective is modular under these two operations. Hence optimal solutions have a coordinatewise least member. As both endpoints of the box increase, the least optimum increases weakly. Indeed take the minimum and maximum of the two optima. They are feasible in the earlier and later box respectively, so modularity forces both to be optimal, and leastness gives the ordering. The next box lies between the current one and its translate by the all-ones vector in endpoint order. Translation preserves the difference constraints and translates the least optimum. Thus consecutive least optima differ by zero or one in each coordinate. They realize all $F_r$ and give a genuine staircase with the specified endpoints. This proves endpoint sufficiency. The least possible cost $2\sum u$ is
$$
 H_m(z)=2\sum_{r=0}^{h}F_r-\mathbf1_{\{m\ {\rm odd}\}}F_h.
$$

## One finite collection of linear forms

Subtract $\ell,g$ from the variables in the uncapped layer problem. [Weighted bipartite matching duality, Proposition 11.6](https://www2.mathematik.tu-darmstadt.de/~paffenholz/data/preprints/geometry_of_optimization.pdf#page=107) with integral weights gives

$$
 F_r=\max_M\left(\sum_{(i,j)\in M}v_{i+j}
   +\sum_{i\ {\rm unmatched}}\ell_i
   +\sum_{j\ {\rm unmatched}}g_j\right),
$$

where $M$ ranges over **partial** matchings of two copies of the $k$ indices. Indeed the residual inequalities have right sides $v_{i+j}-\ell_i-g_j$, the variables are nonnegative and the dual is maximum weight matching. Nonpositive edge weights may be discarded. The bipartite incidence matrix is totally unimodular, giving integral optima on both sides. One elementary determinant proof signs the rows in one part negatively. A square minor either has a column of at most one nonzero, permitting expansion, or has columns summing to zero down the rows and determinant zero.

Expanding the maxima in the unmatched terms gives a fixed finite list
$$
 F_r=\max_j\bigl\{L_j(z)-a_j r-b_j(h-r)\bigr\},\qquad a_j,b_j\in\mathbb Z_{\ge0}.
$$
Here $L_j$ is homogeneous with integral coefficients between zero and $k$.

## A bound independent of the refinement

Drop just the upper bounds $h$ and $1$ in the endpoint constraints, retaining all nonnegative differences and the odd central equality when applicable. Split the resulting cone into finitely many closed cones by prescribing a weak ordering of the values $L_j(z)$, allowing ties. Work within any one cone.

Put $d=6k-1$ and $R=d!\,k^{d-1}$. Every integral $z$ in the cone is a sum of nonzero integral vectors $z_s$ in the same cone with every coordinate at most $R$, allowing the empty sum. Indeed it is a pointed cone in the nonnegative orthant. Intersect it with the unit-sum hyperplane and use the vertices of that compact polytope to express $z$ by at most $d$ rays. On any ray, $d-1$ independent active homogeneous constraints determine an integral direction by signed minors, each of size at most $(d-1)!\,k^{d-1}$. Take the integer parts of the ray coefficients. The remaining vector is integral and belongs to the cone, with each coordinate bounded by $R$. Each summand satisfies the original upper bounds for the **same** $m$, since each bounded quantity is a nonnegative linear form on the cone.

For each fixed $r$, choose a maximizing form for each $z_s$. Among those choices take the index $j$ highest in the common ordering of the unpenalized $L$'s. Then $L_j(z_s)$ dominates every summand's own selected linear part. Its penalty $a_jr+b_j(h-r)$ is no larger than the sum of all the selected penalties, being one of these nonnegative terms. Consequently
$$
 F_r(z)\ge\sum_s F_r(z_s),\qquad H_m(z)\ge\sum_s H_m(z_s).
$$
The second assertion uses the positive multiplicities of the levels, including multiplicity one at an odd center. The left side of the rejection test is linear in $z$, so some $z_s$ already rejects if $z$ does. Conversely every bounded endpoint vector satisfying the constraints gives the computed cost and hence a test. It therefore suffices to use **all** integer endpoint vectors in the cube $[0,R]^d$. In particular, whenever some distinct test works on that specific grid, a test with at most $R$ thresholds works on the very same grid, since its last staircase height is $B_{k-1}$.

## Exact evaluation for all large factors

Let $J=2kR$. On the bounded list each $L_j(z)$ is at most $J$. There is a zero-penalty term, for instance from a perfect matching. Write $c=\max_{a_j=b_j=0} L_j(z)$. For $h\ge 2J$, all allowed vectors on a given parity have stabilized since every excursion is at most $R$. At levels $J\le r\le h-J$ we have $F_r=c$. At $r<J$ only terms with $b_j=0$ need be kept, so $F_r$ depends only on $r,z$. At $h-r<J$ only $a_j=0$ need be kept. In all cases $F_r\ge c$. Thus $H_m=mc+b$, with $b$ a fixed nonnegative integer for this vector and parity. It is computed by summing the excess over $c$ in those two end regions with the indicated multiplicities. This proves the advertised finite test.

Finally take any violating staircase, choose a residue pair with least cost $\sum_i(X_i+Y_i)$, and duplicate its two residues in every coarse block, inserting the copies beside their originals. If the minimum is the unpaired central layer, replace it by three copies. Mirror pairing, seams and step bounds persist. The added cost in $2\sum u$ is twice the minimum, at most $2(2\sum u)/m$, so strict violation persists at $m+2$. For each parity take the first success in the finite prefix, or else minimize over $v$ with $\langle x,v\rangle>c$ the first integer on that parity beyond the prefix strictly greater than $b/(\langle x,v\rangle-c)$. If neither parity ever rejects, the original lattice law is attainable by the repeated-threshold characterization and separation of repeats on sufficiently fine refinements.

## Worst cases on rational masses

For fixed $k\ge6$, let $W_k(Q)$ be the largest first rejecting factor among unattainable mean-one laws on this sum grid whose masses are multiples of $1/Q$. Set $W_k(Q)=0$ if this set is empty, as happens for $Q=1$. We allow a common denominator, without requiring it to be reduced. Then
$$
 W_k(Q)=\Theta_k(Q)
 \quad\text{and}\quad
 W_k(Q)\text{ is eventually affine on each residue class modulo a fixed integer.}
$$
The modulus and the affine functions are effectively computable from $k$. At $k=6$ this quantity is the explicit $M(Q)$ in [the six-cell calculation](GRID.md).

**Upper bound.** Write $x_t=kn_t/Q$ for integer frequencies $n_t$ summing to $Q$. Each positive large-factor gap $\langle x,v\rangle-c$ is at least $1/Q$. The list is finite, so every unattainable law is excluded within $O_k(Q)$ factors, including those excluded in the bounded prefix.

**Lower bound for every large denominator.** Put $N=\lfloor Q/(2k)\rfloor$, $r=Q-2kN$ and suppose $N\ge52$. Take the [translated six-cell family](GRID.md) with $\varepsilon=52/N$. This is a law on $2kN$ observations. Each prefix atom has frequency $2N$, and the final block uses the integral frequencies $2(N-52)$ times the six-observation base vector plus $52$ times the twelve-observation example vector. Append $r$ copies of $T=k-1$. These added observations form a point mass attainable by $Y=1-X$. By the sharp family theorem the original law passes every test with $m\le N/13$. Each passing set is a half-space in the masses, so the mixture passes all those tests too. On the other hand the repeated-threshold potential, $k-6$ zeros followed by $(0,1,2,2,4,4)$ on the final six cells, has right side $26/k$, nonnegative test values and original excess $\varepsilon/(2k)$. Before division by $Q$ the excess after appending is therefore at least $52-26r/k>0$. Thus the law remains unattainable and has a finite first rejecting factor by the end of the preceding section. This proves the lower bound for every sufficiently large $Q$.

**Eventual form.** Choose an explicit $\alpha>0$ with $W_k(Q)\ge\alpha Q$ eventually, for example $\alpha=1/(52k)$. For sufficiently large $Q$ an extremal law passes the entire bounded prefix. In the stabilized list, indexed by $j$ including parity, put
$$
 g_j=k\sum_t n_t v_{jt}-c_j Q.
$$
A positive $g_j$ gives rejection once $m>b_j Q/g_j$ on its parity beyond the prefix. Thus at an extremal law every positive $g_j$ is bounded by a constant independent of $Q$. Indeed the first such factor is at most $M+2+b_jQ/g_j$, where $M$ ends the prefix. For $\alpha Q>2(M+2)$ this forces $g_j\le 2b_j/\alpha$. In particular, entries with $b_j=0$ cannot have $g_j>0$ at such an extremizer.

There are only finitely many patterns recording each $g_j$ as either nonpositive or a fixed positive integer within this bound. Keep patterns with at least one positive entry. For each, the existence of nonnegative integer frequencies with that pattern, mean one and no prefix rejection is a system of linear equalities and weak inequalities in $n,Q$ with integer coefficients and constants. Its set of possible positive $Q$ is eventually periodic. To see this directly, homogenize the constants by one additional nonnegative integer coordinate $s$. The bounded-ray argument above, with dimension and coefficient bound adjusted to the system, gives a finite set of integral generators. Solutions with $s=1$ consist of one generator with $s=1$ plus a sum of generators with $s=0$. Projection to $Q$ gives a finite union of translates of a finitely generated additive submonoid of the nonnegative integers. If it has a positive generator $p$, every occupied residue modulo $p$ contains all values from its least element onward in that residue. Those least elements are computable, for instance by shortest paths on the residues using the generators as steps and costs. Otherwise the projection is finite.

Within a feasible pattern, take the minimum over its positive entries of the first factor on the prescribed parity after $M$ strictly larger than $b_j Q/g_j$. Each such rounded quantity is eventually affine on residue classes modulo $2g_j$. Take a common multiple of these periods and all feasibility periods. On each residue class, the minimum for each pattern and then the maximum over feasible patterns eventually select fixed affine functions, since two affine functions change order at most once unless they agree. The retained patterns include an extremizer for every sufficiently large $Q$ and represent only unattainable laws, proving the claim.
