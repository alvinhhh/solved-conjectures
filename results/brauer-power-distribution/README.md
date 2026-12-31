# How many powers does a Brauer diagram need to stabilize?

[Catalogue](../../README.md) · [Proof](PROOF.md) · [Walks](WORDS.md) · [Limits](LIMITS.md) · [Process](BRIDGE.md)

**🟡 Partial Lean · Unrefereed · 31 December 2026 UTC**

Choose one of the $(2n-1)!!$ labelled matchings on two rows of $n$
points, allowing crossings. Stack copies of that same matching.
The rank is the number of paths from the top to the bottom.
The first positive power at which the rank stops decreasing is
the **index**. From then on, the diagram repeats periodically.

[Section 10 of rStation paper 158](https://rstation.ai/problems/math/papers/158)
leaves open how many elements have each index. The formula below
answers this for the ordinary Brauer monoid $B_n$. The planar Jones
enumeration in the same question remains separate.

## Exact answer

Put $P_0=P_1=1$ and $P_{i+1}=P_i-z^2P_{i-1}$. For $i\ge1$ the
number of diagrams with index at most $i$ is
$$
       n!\,[z^n]\frac{\sqrt{P_iP_{i+1}}}{P_{i+1}-zP_i}.
$$
For example, in degree eight the counts at indices one through
four are $1\,076\,985$, $738\,360$, $191\,520$ and $20\,160$,
respectively. The [full formula](PROOF.md) retains the period,
each power rank, the stable cycle type and the numbers of circles
formed in the stack. The [cyclic-word test](WORDS.md) computes
the index of one input in linear time.

## A random diagram

Write $I_n$ for the index, $S_n$ for the final rank and $r_j$ for
the rank after $j$ copies. Choose uniformly among labelled inputs.
For a single standard Brownian bridge $B$ of duration one, let $L$
be its local time at zero and $V_x$ truncated variation with
threshold $x$. Then
$$
 \left(\frac{I_n}{\sqrt n},\frac{S_n}{\sqrt n},
             \left(\frac{r_{\lfloor x\sqrt n\rfloor}}{\sqrt n}\right)_{x>0}\right)
 \ \Longrightarrow\
 \left(\max|B|, L, \big(L+V_x(|B|)\big)_{x>0}\right).
$$
Use linear interpolation of the third coordinate, with uniform
convergence on compact positive time intervals. The [process
proof](BRIDGE.md) goes through pruning a folded walk. The
[index and stable-rank limits](LIMITS.md) are Kolmogorov and
Rayleigh of scale one, with convergence of all positive moments.
In particular
$$
           \mathbb E I_n\sim\sqrt{\pi n/2}\log 2,\qquad
           \mathbb E S_n\sim\sqrt{\pi n/2}.
$$
[Circle increments](CIRCLES.md) gives an independent Poisson limit
for the entire sequence of increases in the number of new circles
per layer, and an alternative positive-weight transfer from walks.
The [meander representation](MEANDER.md) gives an exact finite
sampling identity with an explicit treatment of ties.

## Context

- [Paper 158, §§3–9](https://rstation.ai/problems/math/papers/158)
  gives the rank reduction, admissible rank sequences, period theory,
  extremal counts and small-degree tables. The contribution here is
  counting with these data fixed and deriving the resulting laws.
  The index-one case alone also follows by multiplying each rank-$r$
  idempotent count in [Dolinka et al., Theorem 18](https://arxiv.org/pdf/1408.2021)
  by the order $r!$ of the corresponding maximal subgroup and summing.
- See [Shalile, Definitions 2.1 and 3.1](https://arxiv.org/pdf/0911.5271)
  for the earlier component words and cycle type following Ram,
  [Kudryavtseva and Mazorchuk, §§6–7](https://publi.math.unideb.hu/paper/1148/download/10_5486_PMD_2007_3354.pdf)
  for the stable permutation, and [Araújo et al., Theorems 5.23
  and 5.31](https://arxiv.org/pdf/2301.04252v3) for conjugacy.
  We count elements. The sampling gives a class probability
  proportional to its size.
- The random pairing is [Pippenger's cyclation](https://arxiv.org/abs/math/0408031).
  The orientation and Ewens sampling procedure already appears in
  [Forien et al., proof of Lemma 4.4](https://arxiv.org/pdf/2306.12102v2#page=16)
  at parameter $N=1$. For cycles and walks conditioned on sign see
  [Abramson and Pitman, Theorems 1 and 14](https://arxiv.org/pdf/1011.3262).
  The [Biane–Yor identity](MEANDER.md#relation-to-the-limiting-law)
  already identifies the two scalar bridge statistics in terms of a
  Brownian meander. The finite rank identities connect these objects
  to diagram powers.
- [Aldous and Pitman](https://doi.org/10.1002/rsa.3240050402)
  obtain reflecting bridges for random mappings. [Burghart and
  Thévenin](https://doi.org/10.1214/24-EJP1237) concatenate fresh
  independent matching layers at fixed width. Here the width grows
  and the layers are identical.

## What Lean verifies

* [The walk proof](../../lean/BrauerWalk.lean) starts with a periodic
  sequence of steps of size one and nonnegative drift. The maximum drop
  in two periods is the least strip parameter $j$ for which a reverse
  crossing between heights $j+1$ and zero is impossible up to vertical
  translation. See [the component calculation](WORDS.md).
* [The recurrence proof](../../lean/BrauerTelescope.lean) derives the Cassini
  identity and telescopes the substitutions for the square of the
  unmarked series. `BrauerTelescope.squaredSeriesOfNonzero` assumes the
  base and recursion at nonsingular arguments and the nonzero
  denominators. It gives the square of the expression inside the
  coefficient extraction in (3) of [the proof](PROOF.md).

The matching factorization, its translation into these recurrences
and walks, coefficient extraction and the probability results have
written proofs. After [setup](../../lean/README.md), run
`(cd lean && lake env python3 -B check.py BrauerWalk BrauerTelescope)`
from the repository root.

## Checks

Run the following commands from this directory with Python 3.10
or newer. Both scripts use the standard library.

~~~sh
python3 -IB verify.py
python3 -IB verify_words.py
~~~

[The enumeration check](verify.py) stacks every input through
degree six, verifies the degree-eight index and period table, and
checks exact coefficients and pruned walks through degree twelve.
[The word check](verify_words.py) compares the signed components
and deletion procedure with direct multiplication through degree
six. It also checks the positive-rank component law in (12) for
those degrees. Its deterministic perturbation tests the ordering
and pruning, leaving the probability argument to the proof.
These finite checks supplement the written proofs.
