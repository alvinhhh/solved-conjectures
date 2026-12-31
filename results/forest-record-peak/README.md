# Where the forest record count peaks

[Catalogue](../../README.md) · [Proof](PROOF.md) · [Strict log-concavity](CONCAVITY.md) · [Lean coverage](FORMAL.md) · [Rounding theorem](../../lean/RecordPeaks.lean) · [Integer recurrence](../../lean/RecordTable.lean)

**🟢 Partial Lean with computer-assisted proof · Unrefereed · 31 December 2026 UTC**

A record in a rooted forest on the ordered labels $1,\ldots,n$ is a vertex with a larger label than each of its strict ancestors. Let $R(n,k)$ count such forests with $k$ records. A mode of row $n$ is any index $j$ maximizing $R(n,j)$.

[Lillo, Rosas and Trandafir, §§5.2–5.3](https://arxiv.org/html/2510.12536v1#S5.SS2) prove log-concavity and locate the peak for trees. For forests they verify log-concavity through order 900 and ask for the asymptotic location of the peak. [Blake Stone, Theorem 1, dated 25 December 2026](https://github.com/blakestone-x/math/blob/f2bd9b0a8488cedf22a102f4bfce6dfc1bcea266/Combinatorics/Lillo-Rosas-Trandafir-Forest-Record-Peak-Uniform-Rayleigh-Local-Limit-20261225/audited.tex#L28-L44) gives a uniform Rayleigh local limit, the leading peak height and $j\sim\sqrt n$ for every mode. The results below locate the peak on the integer scale and describe its motion.

## Shape and motion

* [Strict log-concavity](CONCAVITY.md) holds at every interior index $2\le k<n$. There is either one mode or a pair of consecutive modes.
* [Consecutive orders](CROSSING.md) satisfy $j_n\le j_{n+1}\le j_n+1$ for **every** choice of modes. Each positive integer occurs as a unique mode. A comparison between neighboring counts can be tied at only one order, if at all.

## Which integer?

Write $s=\sqrt n$, let $\gamma$ be Euler's constant and put
$$
 U(s)=s+\log s+\gamma,\qquad
 V(s)=U(s)+\frac{2-\log s-\gamma-\zeta(2)}{2s}.
$$
The [refined formula](REFINEMENT.md) for every mode is
$$
 j_n=\left\lfloor V(s)+O\!\left(\frac{(1+\log s)^2}{s^2}\right)\right\rfloor.
$$
The perturbation inside the floor may depend on the mode. Outside this shrinking distance from an integer, $\lfloor V(s)\rfloor$ is the unique mode.

The [number of exceptions](EXCEPTIONS.md) through order $X$ to the rule $j_n=\lfloor V(\sqrt n)\rfloor$ is $O(X^{1/3})$. The shorter prediction $\lfloor U(\sqrt n)\rfloor$ misses
$$
 \sqrt X\left(\tfrac12\log X+\gamma+\zeta(2)-3\right)+O(X^{1/3})
$$
times. These estimates hold uniformly over all choices of modes. The number of tied rows satisfies a stronger bound.

## Can two indices tie?

At most [$O((\log X)^2)$ rows through order $X$ have a tie](FEWTIES.md). An [analytic comparison](CONTOUR.md) predicts the unique mode with at most that many exceptions. For any fixed $\epsilon>0$, truncating the [asymptotic expansion](ALLORDERS.md) sufficiently late gives a simpler rule with [$O_\epsilon(X^\epsilon)$ exceptions](SPARSE.md).

A separate [divisibility test](TIES.md) excludes every tie for $n\le10^8$. This last bound uses exact computation. A tie at a sufficiently large order would require at least five distinct prime factors of $n$. Whether any tie occurs remains open.

## Proofs and checks

The [coefficient formula](PROOF.md) follows either from the generating function in Proposition 3.8(c) or directly from the [deletion recurrence](RECURRENCE.md) in Proposition 2.9. The first proof estimates neighboring differences near the peak without a shape assumption. A separate [finite proof](FINITE.md) gives rational brackets for every order and an [explicit rounding window](ROUNDING.md) around $U$.

Run these standard-library Python checks with either `-IB` or `-IBO`.

* [`python3 -IB verify.py`](verify.py) checks 248 cubic differences, the harmonic base case, 378 small interior inequalities, 136 coefficient comparisons and all 1,441 nonempty labeled forests through order five.
* [`python3 -IB finite_checks.py`](finite_checks.py) checks all maximizing indices through order 100 and all 1,128 adjacent slopes through order 48.
* [`python3 -IB crossing_checks.py`](crossing_checks.py) checks the first six transitions, 34 bounds on consecutive crossings and all 630 comparisons through order 36.

* [`python3 -IB sieve.py`](sieve.py) checks the divisibility obstruction by enumerating products of admissible prime powers. It also checks the difference identity in 441 cases.
* [`python3 -IB parallel.py`](parallel.py) uses an [independent meet-in-the-middle enumeration](PARALLEL.md). Both checkers cover 1,264,758,794 pairs before filtering.

[RecordTable](../../lean/RecordTable.lean) starts from the natural-number recurrence in Proposition 2.9, including the empty entry, support and singleton convention. The [formal proof](FORMAL.md) shows that this recurrence determines a unique table. For $1\le k\le n$, its entries agree with the coefficient formula after conversion to real numbers. [RecordInteger](../../lean/RecordInteger.lean) transfers strict log-concavity and the rounding window around $U$ to its integer entries and all maximizing indices. The forest interpretation and Cayley counting remain external. Motion across orders, refinement to $V$, exception counts and the divisibility proof are separate written arguments.

Lean proves strict log-concavity independently of the cubic check in the written proof. The tables of small cases can also be evaluated directly from the displayed recurrences.

From the repository's `lean` directory, run `lake env python3 check.py RecordTable` to compile the dependencies, inspect axioms and replay the declarations.
