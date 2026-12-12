# Recovering Schreier counts from maximal counts and back

[Catalogue](../../README.md) · [Proof](PROOF.md) · [Lean statement](../../lean/SchreierAnswer.lean) · [Coefficients and independent checks](verify.py)

**✅ Fully Lean verified · Unrefereed · 11 December 2026**

## Question and answer

Hùng Việt Chu and Zachary Louis Vasseur, [*Linear Recurrences of Generalized Schreier Sets Revisited*](https://cs.uwaterloo.ca/journals/JIS/VOL29/Chu/chu27.pdf#page=14), *Journal of Integer Sequences* 29 (2026), 26.2.2, §4, Problem 7. The same question is [Problem 4.1 in arXiv v3](https://arxiv.org/pdf/2506.14312v3#page=13).

For positive integers $p,q,n$, let $S_n$ count nonempty sets of positive integers with maximum $n$ and $q\min F\ge p|F|$. Let $M_n$ count the equality case. The article asks how to compute one sequence from the other.

**As printed, no coefficients exist.** The sum uses $S_i$, so its value cannot depend on $n$, while $M_n$ takes different values.

**With fixed forward shifts, both directions work.** This interpretation follows the examples in Theorems 8 and 9. Reduce $p/q$ to lowest terms, using $p,q$ for the reduced pair. Choose $1\le b\le q$ with $pb=qa+1$ for an integer $a\ge0$. With $E$ the forward shift, put $\Delta=E-1$. Then

$$
M=(1-E^a\Delta^b)S,\qquad
S=\left(1+\sum_{r=1}^q E^{\lceil pr/q\rceil}\Delta^{r-1}\right)M.
$$

These are fixed integer combinations of shifts from $0$ through $p+q-1$. The key is to count sets by the excess of $q\min F$ over $p|F|$. Differences increase the threshold for that excess by $p$, and translation changes it by $q$.

## Earlier work

The source gives a common recurrence and the cases $p=1$ or $q=1$. [Beanland, Chu and Finch-Smith, Lemma 2.1](https://www.fq.math.ca/Papers/60-4/chu12282021.pdf#page=2) use a related argument with terminal elements. [Belbachir, Komatsu and Szalay, equation (3)](https://publicatio.uni-sopron.hu/468/1/s12175_014_0203_0_u.pdf#page=2) study the underlying sums along rays of Pascal's triangle.

The contribution is the explicit conversion in both directions at every positive index for arbitrary parameters. The [proof](PROOF.md) also determines the freedom in the coefficients. Searches through 12 December 2026 across the article versions, related literature, public repositories and indexes found no earlier equivalent general pair of transforms. Citation coverage is incomplete.

## Verification

[`lean/SchreierAnswer.lean`](../../lean/SchreierAnswer.lean) proves `SchreierCount.answer` from the actual families of finite sets. It includes reduction by the gcd, the literal obstruction, the two difference identities and existence of fixed integer coefficient vectors. [`not_constant_cast`](../../lean/SchreierLiteral.lean) also handles a constant in any characteristic-zero ring. The classification of all transforms, optimality and convergence criterion in the last section of the proof are additional written arguments outside the Lean claim.

The [pinned setup](../../lean/README.md) checks 36 named declarations across nine modules in Lean 4.35.0. It allows only `propext`, `Classical.choice` and `Quot.sound` in the axiom audit. From the repository root run

```sh
python3 -B results/schreier-shifts/verify.py
cd lean
lake exe cache get
lake env python3 -B check.py SchreierAnswer
```

The Python checker compares binomial counts with exhaustive subsets, verifies both formulas and multiplies the two shift polynomials modulo the shared recurrence. Its `coefficients(p, q)` function returns the two vectors in order of increasing shift.

AI systems developed and formalized the two transforms and independently checked the argument and its scope.
