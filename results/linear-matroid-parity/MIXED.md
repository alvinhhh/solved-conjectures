# Independent pairs with optional single vectors

At each label $i$ take two independent vectors $a_i,b_i$ over a field. Some labels are marked. A packing may take both vectors at a label, or take only $a_i$ if $i$ is marked, or take neither. All vectors taken must be jointly independent. The size of a packing counts vectors.

**Theorem.** For $k\ge 2$, the complex of subsets of the labels with no packing of size at least $2k-1$ is $(3k-3)$-collapsible.

**Consequence.** Over a field of characteristic two with more than two elements, this proves the $3r/2$ bound for **all** symmetric rank-two generators at every even $r\ge 2$, allowing nonzero diagonals. Combined with the [alternating case](PROOF.md), it proves [Lew's Conjecture 3.5.13](https://www.math.cmu.edu/~alanlew/files/theses/phd%20thesis.pdf#page=76) over every field except possibly $\mathbb F_2$ even when skew-symmetry is read as the transpose equation alone. Over $\mathbb F_2$ the alternating case still holds.

## 1. Lifting packings to pairs

Add a vector $a_0$ on a fresh independent coordinate. Form a new list of ordinary pairs with distinct names:

* $P_i=(a_i,b_i)$ for every label,
* $Q_{ij}=(a_i,a_j)$ for every unordered pair of distinct indices among the marked labels and $0$.

An independent selection of $k$ new pairs uses no original label twice, since that would repeat a vector. Dropping $a_0$ gives a packing of size $2k$ or $2k-1$. Conversely, from a packing of size at least $2k-1$ take $k$ whole pairs if possible. Otherwise keep all whole pairs and enough singles to reach exactly $2k-1$, then add $a_0$ and pair the singles arbitrarily. Thus the supports of independent $k$-selections, viewed on the original labels and omitting $0$, define precisely the forbidden sets needed here.

For a selection $B$ put $m_i(B)$ equal to the multiplicity of original label $i$, counting two for $P_i$ and one for an endpoint of a $Q$. For a real cost vector $w$ put $w_0=0$ and lift costs linearly to
$$
             W(P_i)=2w_i,\qquad W(Q_{ij})=w_i+w_j .
$$
Then $W(B)=m(B)\cdot w$. If there is no selection, the complex is a simplex and we are done.

## 2. The rank of the active constraints

Suppose $w\ge0$, all $W(B)\ge1$, and equality holds for a nonempty family $\mathcal B$ consisting of all minimizers. Write $U$ for the union of their original supports and $J$ for the set of all new pair names used in them. We claim
$$
       |U|-\operatorname{rank}_{\mathbb R}\{m(B):B\in\mathcal B\}\le 3k-3.       \tag{1}
$$

The linear lift $\mathbb R^U\to\mathbb R^J$ is injective. Indeed, a vector $h$ in its kernel has $h_i=0$ at every used $P_i$ and $Q_{0i}$. In a minimizer containing $a_0$, re-pair all singles to put any chosen one with $a_0$. Independence and cost are unchanged. If a minimizer uses singles without $a_0$, replace any one single by $a_0$. This preserves independence, since $a_0$ is fresh, and cannot increase the cost by nonnegativity. Hence the replacement is also a minimizer. There were at least two singles, so any chosen one can be retained and paired with $a_0$. This proves injectivity.

Restrict the new list to $J$. The minimizers form a full-support face $F$ of the parity-base polytope there. By [the parity-base dimension bound, equation (1)](PROOF.md#1-reduction-to-an-exposed-face), $|J|-\dim F\le3k-2$. The subspace of costs on $J$ **vanishing** on all the minimizers has dimension $|J|-\dim F-1$ since their indicators lie in the hyperplane of coordinate sum $k>0$. The lift injects the nullspace of the rows $m(B)$ on $U$ into that subspace. This proves (1).
## 3. A nonnegative version of the collapse lemma

For independent thresholds $0<\delta_i<1/(2k)$ and each subset $S$ minimize
$$
       \sum_i w_i^2 \qquad\text{subject to}\quad
       w\ge0,\quad m(B)\cdot w\ge1\ \text{for every selection }B,\quad
       w_i\le\delta_i\ (i\in S).
$$
This is feasible exactly for faces. A forbidden support in $S$ contradicts the total multiplicity bound $2k$. Otherwise a strictly feasible point uses $\delta_i/2$ on $S$ and $2$ elsewhere. Strict convexity and coercivity give a unique minimizer, continuous in the thresholds by the comparison with strictly feasible points in the [collapse lemma](MATCHING.md#1-a-collapse-lemma). Here the test points are bounded uniformly, so the minimizers are bounded too.

As in that proof, choose thresholds generically for all faces at once. No unused upper bound holds with equality, and for any feasible system of equalities among the constraints, the upper-bound rows are independent modulo the span of the other rows in the system. Indeed the first exclusions are relatively closed with empty interior by continuity and independence from unused thresholds. The second exclusions are finitely many proper affine hyperplanes, one from a fixed dependence involving upper-bound rows per dependent system.

At a minimizer let $T=\{i:w_i=\delta_i\}$ and $D=\{i:w_i\le\delta_i\}$. Every $i\in T$ belongs to an active selection row, since otherwise decreasing the positive $w_i$ slightly would be feasible and decrease the objective. Thus if there are no active selections, $T$ is empty. Otherwise $T\subseteq U$ and independence modulo the active rows, together with (1), gives $|T|\le3k-3$.

The minimizer persists if only the upper bounds in $T$ are imposed. A better point for this relaxation would give a better point along a short segment, since the dropped inequalities were strict. Consequently the faces with this minimizer are exactly $[T,D]$. Remove the intervals in **decreasing** order of minimum objective value. A coface of $T$ has value at least that for $T$, and in case of equality it has the same minimizer by uniqueness for $T$. Thus all remaining cofaces of $T$ are contained in $D$. This is the required collapse.

## 4. Rank-two symmetric matrices in characteristic two

Let $A_i$ be symmetric of rank two over a field $K$ of characteristic two. Over an algebraic closure write
$$
       A_i=U_i H_i U_i^\mathsf T,\qquad U_i=[a_i\ b_i],\qquad
       H_i=\begin{pmatrix}\epsilon_i&1\\1&0\end{pmatrix}.
$$
Here $\epsilon_i=0$ in the alternating case and $\epsilon_i=1$ otherwise. To see this, split off the radical of the symmetric form. On the nonsingular plane the alternating case is standard. In the other case normalize a vector of nonzero norm to norm one. A nonzero isotropic vector exists because the norm is the square of a nonzero linear form. Its pairing with the first vector is nonzero by nonsingularity, so rescale it to make that pairing one. Change back by congruence. Mark precisely the labels with $\epsilon_i=1$.

For any coordinate set $J$, apply Cauchy–Binet twice to the principal minor on $J$ of $\sum_i x_i A_i$. A term chooses two equal-size column sets $P,Q$ in the concatenation of the $U_i$. Terms with $P\ne Q$ cancel in pairs by symmetry and characteristic two. For $P=Q$ the middle determinant factors over the blocks $x_i H_i$. Its single-column factors can only be $\epsilon_i x_i$ for the first column, since the second diagonal entry is zero. A double-column factor is $x_i^2$. Therefore
$$
 \det\left(\sum_i x_i A_i\right)_{J,J}
      =\sum_{P}\det(U_{J,P})^2 \prod_i x_i^{m_i(P)},
$$
where the sum is over choices allowed by the marking with $|P|=|J|$, and $m_i(P)$ counts columns at $i$. Distinct choices have distinct monomials.
The largest size of a principal minor with nonzero determinant polynomial is exactly the maximum packing size, by the independent-column criterion. A symmetric matrix has a nonsingular principal submatrix of order its rank. Indeed the images of the coordinate vectors span the quotient by its radical and a basis chosen from them has nonsingular Gram matrix. It follows that no specialization has rank greater than the maximum packing size.

Now suppose $|K|>2$. Since the degree in each separate variable is at most two, a nonzero determinant polynomial has a nonzero evaluation on $K$ by repeated univariate interpolation. In particular the **attained** maximum rank over $K$ equals the packing size. Using the extension for the factorization has not enlarged the set of coefficients in the matrix span. Applying this equality to every subfamily and taking $r=2k-2$ gives the consequence.

This final step can fail over $\mathbb F_2$. For $\operatorname{diag}(1,1,0)$ and $\operatorname{diag}(0,1,1)$ the generic determinant $xy(x+y)$ is nonzero but every sum over $\mathbb F_2$ has rank at most two. This example exhibits the failure of the reduction, and leaves the collapsibility bound itself undecided under the transpose-only convention over that field.
