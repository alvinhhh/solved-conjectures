# The covering function is submultiplicative on coprime integers

[Catalogue](../../README.md) · [Proof](PROOF.md) · [Lean theorem](../../lean/CoverProduct.lean) · [Finite checks](verify.py)

**✅ Fully Lean verified · Unrefereed · 11 December 2026**

**Answer to McNew and Setty, Conjecture 4.4.** For all positive coprime integers $m,n$,

$$
c(mn)\le c(m)c(n),
$$

with equality exactly when $m=1$ or $n=1$.

Here $r(k)$ is the largest number of residues modulo $k$ covered by congruence classes with distinct moduli greater than one dividing $k$, and $c(k)=1+r(k)/k$. The empty selection is allowed.

View a residue modulo $mn$ as a point in a grid. On each row, several classes can compete for the same modulus. Keep one of them. On each column, make another legal choice that recovers every remaining hit from moduli dividing just one factor. For each second-coordinate modulus $e$, we count repeated first-coordinate hits and charge at most $n/e$ points for each repetition. Two one-period estimates make this cost small enough for strict inequality.

## Source and prior work

Nathan McNew and Jai Setty, [*On the densities of covering numbers and abundant numbers*](https://doi.org/10.1090/mcom/4209), [arXiv:2507.23041v2](https://arxiv.org/abs/2507.23041v2), 10 February 2026. The [definitions on p. 6](https://arxiv.org/pdf/2507.23041v2#page=6) and [Conjecture 4.4 on p. 7](https://arxiv.org/pdf/2507.23041v2#page=7) are the reference for this result. The [author copy](https://www.nathanmcnew.com/covering.pdf#page=7) also states the conjecture. Theorem 4.3 in the preprint gives the weaker bound $c(mn)\le c(m)\sigma(n)/n$. The argument here is independent of that theorem.

[Chengyi Fang](https://zenodo.org/records/24990628) studies the equivalent deficit $k-r(k)$ and obtains exact formulas for restricted families of periods. [Michael Schroeder](https://zenodo.org/records/22874487) studies maximum covered density for prescribed lists of moduli. The product estimate here applies to every coprime pair without a restriction on the prime factors or an assumption on disjointness.

Checks on 12 December 2026 UTC included both arXiv versions, the author copy, citing works in OpenAlex, arXiv and Zenodo searches, mathematical problem trackers, GitHub and the [reference catalogue](https://github.com/1337isnot1337/solved-conjectures). We found no earlier proof or disproof of the general inequality in those searches. The cited page and theorem numbers refer to arXiv v2.

## Verification

The declarations audited with Lean 4.35.0 use at most `propext`, `Classical.choice` and `Quot.sound`.

[CoverBasic.lean](../../lean/CoverBasic.lean) defines the maximum over all subsets of permitted moduli and proves attainment by a full assignment. [CoverLower.lean](../../lean/CoverLower.lean) and [CoverGreedy.lean](../../lean/CoverGreedy.lean) prove the two single-period estimates. [CoverRouting.lean](../../lean/CoverRouting.lean) and [CoverLoss.lean](../../lean/CoverLoss.lean) prove the grid bound. [CoverScalar.lean](../../lean/CoverScalar.lean) gives its strict numerical consequence. [CoverProduct.lean](../../lean/CoverProduct.lean) proves `CoverIndex.submultiplicative`, `CoverIndex.strict` and `CoverIndex.equality_iff`.

After the [pinned Lean setup](../../lean/README.md), run from this directory

```sh
(cd ../../lean && lake env python3 -B check.py CoverProduct)
python3 -B verify.py
```

The first command checks the seven modules and 59 named declarations, including a kernel replay. The second uses Python 3.10 or later and only the standard library. It is a separate regression check. The theorem uses no numerical search.

The verifier computes both extrema for full systems through period 59. To reduce the search it translates all residues simultaneously. If the previous moduli have least common multiple $L$, shifts by multiples of $L$ preserve those choices and have $\gcd(L,d)$ orbits modulo the next divisor $d$. Each orbit has a representative between $0$ and $\gcd(L,d)-1$. This visits 129,645 representatives in total, treating the final singleton analytically. The singleton can overlap an existing hit when the union is nonempty, or add a point when it is not full. The verifier repeats the search without translation reduction through period 47.

It tests 191 ordered coprime pairs with product at most 59, 607 instances of the scalar estimate, and 2,782 sampled systems with both factors at most 47. For the sampled systems it compares the original cyclic union and its grid reconstruction at every point.

AI systems developed and formalized the proof and independently checked the argument and its scope.
