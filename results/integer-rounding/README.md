# Integer voting weights by deterministic rounding

**🟡 Partial Lean · Unrefereed · 27 December 2026 UTC**

Given rational weights and a quota with a unit gap between winning and losing coalitions, how can one find small integer weights for exactly the same game? Kawana and Matsui give an interval containing a successful scale. Their [concluding question](https://arxiv.org/pdf/2101.07621v2#page=20) asks for an efficient construction and raises the bit length of a rational choice.

[The proof](PROOF.md) gives two deterministic algorithms, polynomial in the binary length of the rational point. Both preserve every coalition outcome and equality of weights. Both bounds include the quota.

* **Round down.** We find a rational scale of polynomial bit length in the exact interval of [Theorem 4.1](https://arxiv.org/pdf/2101.07621v2#page=13). Each output coordinate is at most $( (2-\sqrt 2)n+\sqrt2-1 )$ times its input value. Integrating the fractional parts lets us discard half the interval at a time without visiting every jump.
* **Round to nearest.** A different quota and a weighted average of the errors give a factor $n/4+\max(1,\lceil\log_2 n\rceil)/2+3/4$. The proof uses a distribution to find a good interval. The algorithm computes its integrals exactly and uses no random samples.

The supplied quota $q$ and weights $w_i$ are at least one. Each winning sum is at least $q$ and each losing sum at most $q-1$. For the source problem, a promised weighted game without null voters is given by both explicit boundary lists. A rational linear program first supplies the point. The routines take that point as input. They do not check the promise or minimize the resulting weights.

## How small can the factors be?

The [lower bound](LOWER.md) shows that even an optimal integer representation can cost a factor of at least $n/8-O(\sqrt{n\log n})$ relative to the corresponding linear relaxation. The same games give this gap for each of three objectives, the quota, the largest weight and the sum of weights. Thus the order of growth is linear. The leading constant remains open.

For the nearest rule, the [absolute-error criterion](CERTIFICATE.md) itself can require a logarithmic excess above $n/4$. This second statement concerns arbitrary rational weight vectors and the specified sufficient test. It gives no lower bound on what another rounding method could achieve.

## Example

With $q=11/4$ and weights $(7/4,3/2,5/4)$, every pair wins and every singleton loses. The following calls can be run from this directory.

~~~python
from fractions import Fraction as F
from verify import floor_rule, nearest_rule

q, w = F(11, 4), (F(7, 4), F(3, 2), F(5, 4))
print(floor_rule(q, w))    # (Fraction(69, 32), 4, (3, 3, 2))
print(nearest_rule(q, w))  # (Fraction(2, 1), 5, (4, 3, 3))
~~~

The first entry is the chosen scale. The other entries are the integral quota and weights. For $q<2$ the nearest routine returns `None` for the scale and all ones for the representation. Every nonempty coalition then wins. In the general nearest rule the absolute error is continuous even at ties, so a positive maximum at a density endpoint is enough.

## Prior work

Kawana and Matsui's [COMSOC 2018 paper, Theorems 4 and 5](https://comsoc-community.org/assets/proceedings/comsoc-2018/KawanaMatsuiCOMSOC2018.pdf#page=6) already gives the floor interval and a randomized procedure on an interval shifted by $\epsilon$. It asks for derandomization. The exact statement addressed here is in [arXiv v2, §4 and pp. 20–21](https://arxiv.org/pdf/2101.07621v2#page=12). The [journal version](https://doi.org/10.1007/s11238-021-09831-2) appeared in *Theory and Decision* 93 (2022), 131–150. The question is cited by preprint version because the complete journal text was unavailable for comparison.

Scale choice and nearest rounding also appear in voting design, for example in [Aziz, Paterson and Leech, §3.3](https://www.dcs.warwick.ac.uk/reports/cs-rr-434.pdf#page=6) and [Wu, Algorithm 2](https://tzin.bgu.ac.il/~omerlev/comsoc/papers/paper84.pdf#page=9). Here the factor compares each output coordinate with a supplied feasible point while preserving the entire game.

[Long](https://doi.org/10.1137/20M1359584) proves integrality gaps for partial sign constraints with nonnegative unknowns. In the uniform witness there the all-ones vector already attains the minimum sum if every coordinate must be at least one. [Chandrasekaran, Thaler, Ullman and Wan, p. 392](https://karthik.ise.illinois.edu/pubs/private-marginals.pdf#page=6) discuss real and integer threshold weight. The games in [the lower bound](LOWER.md) impose all coalition constraints with a variable quota and a positive unit lower bound on every coordinate.

## Verification

[KMRule](../../lean/KMRule.lean) proves the separation and positivity of the integral representation from the scalar error test. [KMArc](../../lean/KMArc.lean) proves the initial potential inequality. [KMBisect](../../lean/KMBisect.lean) proves the bisection invariant and the formula on an interval without interior jumps. [KMSearch](../../lean/KMSearch.lean) proves jump separation, existence of a successful rational in the final interval for $n\ge2$, and `IntegerRounding.exact_floor_scale` for all $n\ge1$. The conclusion gives positive integer weights, the two implications for all coalitions and the floor factor, assuming just the input bounds and the stated numerator encoding.

Both lower bounds are written proofs. The nearest rule in Lean assumes a scale passing the absolute-error test and $q\ge2$. The nearest-scale existence and search, bit complexity, initial linear programming step and correspondence with the executable implementation are covered by the written argument.

The [exact Python implementation and tests](verify.py) use standard-library integers and fractions. They first try a candidate near the upper endpoint, then use bisection if necessary. The tests cover 671 small margin points, 29,244 coalition comparisons across the two rules, independent integral and floor checks, and large rational inputs including cases that exercise both bisections.

Run from the repository root.

~~~sh
(cd lean && lake env python3 -B check.py KMSearch)
python3 -B results/integer-rounding/verify.py
~~~
