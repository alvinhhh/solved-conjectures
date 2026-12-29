# The limit for degree-monotone path saturation

[DegreeMonotoneLimit.lean](../../lean/DegreeMonotoneLimit.lean) proves the limit argument in [the written proof](PROOF.md) conditional on three finite graph inputs. In the namespace `DegreeMonotoneLimit`, the theorem `exists_limit` gives, for \(k\ge 7\),
\[
 \lim_{n\to\infty} \frac{h(n,k)}{n}
   = \inf\{e(J)/|J|: J\text{ connected, ready and saturated for }k\}.
\]
The theorem `limit_eq_inf` also gives nonemptiness of the set on the right. It is stated for \(k=q+1\) with \(q>0\) whenever the inputs hold. The result does not evaluate the infimum numerically.

## Graph definitions and the minimum

A graph of order \(n\) is a simple graph on `Fin n`. An increasing path is an injection from `Fin k` with adjacent consecutive vertices and nondecreasing labels. Saturation tests every missing edge and uses the degrees of the graph after insertion. Readiness keeps the graph fixed and raises only the specified label. It requires an increasing path of order \(k\) anywhere or one of order \(k-1\) ending at the specified vertex.

For \(k\ge 2\), the empty graph has no forbidden path. Among the graphs with this property choose one maximal under inclusion. Every single missing edge then creates a forbidden path, even though increasing-path containment need not be monotone under edge addition. This proves `saturated_exists`. The number `h n k` is the infimum in the naturals of the realized saturated edge counts. Theorems `h_attained` and `h_le` prove attainment and minimality.

## Inputs from the written proof

* `Packing q` assumes additivity of realizable upper budgets for ready saturated graphs under disjoint union. It also assumes such graphs of orders \(q\) and \(q+1\), each with at most \(q/2\) edges per vertex. The written witnesses are the clique and the clique with one edge deleted.
* `Components k` assumes that for each nonempty ready saturated graph of maximum degree at most \(D\), its order and size are sums of the orders and sizes of a nonempty family of connected ready saturated blocks under the same degree bound. The inductive predicate `Accounting` records the two sums. The component averaging inequality is proved in `account_bound`.
* `Reconstruction q` assumes that for each \(0<\rho\le 1/(4q)\) there are fixed \(M>0\) and \(C\ge 0\), with \(1/M\le\rho\), such that every sufficiently large minimizer \(G\) of order \(m\) satisfying \(e(G)\le qm/2\) admits the following data. There is a nonempty ready saturated graph \(J\) of maximum degree at most \(M+1\), with integer counts \(T>0,u,w,L,F\) as in the reconstruction. The record `Cut` requires
  \[
  \begin{aligned}
   u &\le q\rho m, & w &\le q\rho m+C,\\
   4m/3 &\le e(G)+C, & F>0 &\implies 7m/5\le e(G)+C,\\
   |J| &\ge T(m-u-w)+L+F,\\
   e(J)&\le T(e(G)+4qw+12q e(G)/M)+4L/3+15F/11.
  \end{aligned}
  \]
  Here \(u=|U|\), and replacing \(|W|\) by the degree sum \(w\) weakens the vertex bound. A single constant \(C\) covers the additive errors. No upper bounds on \(T,L,F\) are needed.

These inputs leave the disjoint-union and component arguments, padding witnesses, counting bounds, cutoff construction and path checks for the replacement pieces in the written proof. No hypothesis asserts convergence or an asymptotic comparison with the infimum.

## Estimates proved in Lean

For \(n\ge q^2\), use \(r=n\bmod q\) large padding graphs and \(\lfloor n/q\rfloor-r\) small ones. This proves the sparsity premise for the minimizer. Given a connected ready saturated block of order \(s\) and density \(d\), pad exactly \(q^2+((n-q^2)\bmod s)\) vertices and fill the rest with copies. The theorem `pack_block` gives
\[
 h(n,q+1)\le dn+q(q^2+s)/2.
\]
Approximating the infimum by one fixed block gives the upper half of convergence.

For the other half, write \(x=e(G)/m\), \(z=22q^2\rho+\delta\), with \(\delta>0\). Under
\[
 C\le\delta m,\qquad (5q+z)C\le\delta m/2,
\]
the theorems `core_charge` and `cut_bound` prove \(e(J)\le (x+z)|J|\). The lower attachments, upper endings and lost vertices contribute leading coefficients \(4,6,1\) in units of \(q^2\rho m\). Since \(2q\rho\le 1/2\), doubling their sum suffices. The two counting inequalities pay for \(L\) and \(F\) separately, using the stronger one only when \(F>0\).

Thus `uniform_bound` gives \(c_{M+1}\le h(m,q+1)/m+22q^2\rho+\delta\) eventually for every \(\delta>0\), with \(M\) fixed first. Here \(c_D\) is the infimum restricted to maximum degree at most \(D\). The theorem `degree_cap` takes \(\rho=\min(1/(4q),\varepsilon/(22q^2))\) and proves \(c\le c_{M+1}\le c+\varepsilon\). The value of \(M\) comes from the reconstruction hypothesis. The formalization does not compute the cutoff, bound the order of a block, or address the separate stability and small-order results.

From the Lean directory, run `python3 -IB check.py DegreeMonotoneLimit`.
