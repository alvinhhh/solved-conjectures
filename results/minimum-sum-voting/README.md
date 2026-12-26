# Minimum-sum representations of weighted games

[Catalogue](../../README.md) · [Five types](FIXED.md) · [Uniqueness](UNIQUE.md) · [Two-type count](COUNT.md) · [Independent pairs](PROOF.md)

**🟡 Partial Lean · Unrefereed · 26 December 2026 UTC**

A coalition wins if its total weight reaches the quota. We use nonnegative integer voter weights and an integer quota. A voter's type is determined by which other voters can replace them without ever changing a coalition's outcome. In a type-preserving representation, equivalent voters have equal weight. The objective counts every voter's weight once and excludes the quota.

## Three questions of Freixas and Kurz

The page numbers below refer to the [2013 preprint](https://arxiv.org/abs/1103.0868v2) of [*On minimum integer representations of weighted games*](https://doi.org/10.1016/j.mathsocsci.2013.10.005).

**How many minimum-sum representations can preserve the types?** [Conjecture 3.8, p. 14](https://arxiv.org/pdf/1103.0868v2#page=14) proposes at most $t-2$ for $t$ types. In the integer setting of §3.2, **five types already allow arbitrarily many**. At quota 72 take three voters of weight 20, four of weight 13 and six of weight 12. The remaining two voters take weights $(28+i,44-i)$ for $i=0,1,2,3$. These are exactly four optimal assignments at total 256. Each represents the same game with five distinct types.

The [fixed-type family](FIXED.md) has exactly $2k-2$ optima on $5k+t-5$ voters for every $t\ge5$ and $k\ge3$. All preserve types even if the optimization allows unequal weights within a type. The [independent-pair construction](PROOF.md) gives $2^r$ optima with just $10r+4$ voters and $2r+2$ types. [Proposition 3.7](https://arxiv.org/pdf/1103.0868v2#page=13) already gives growing multiplicity as the number of types increases.

**Can the unique minimum-sum representation fail to be a componentwise minimum?** [Section 6, p. 27](https://arxiv.org/pdf/1103.0868v2#page=27) asks this separately. **Yes.** Use quota 35, five voters of weight 7, seven of weight 5 and three more with weights $(16,16,19)$. The total 121 is uniquely optimal over arbitrary individual weights. Changing the triple to $(17,17,18)$ preserves all outcomes and lowers the last weight. [The proof](UNIQUE.md) also gives a family in which the possible decrease is unbounded.

This example contradicts the assertion following program (1) in [Freixas and Kaniovski, §4.1, p. 741](https://doi.org/10.1016/j.ejor.2013.09.010) ([author manuscript, p. 6](https://serguei.kaniovski.wifo.ac.at/fileadmin/pdf/msr_index.pdf#page=6)). Their feasible vectors separate every winner strictly from every loser. Such an integer vector admits quota one plus the maximum losing weight, so removing the quota variable leaves the same feasible weight vectors. A unique optimizer is minimal in the componentwise order. It need not be least. This distinction leaves Proposition 4.1(iii) intact.

**How many nonisomorphic weighted games have two types?** For [§5, p. 25](https://arxiv.org/pdf/1103.0868v2#page=25), the [exact count](COUNT.md) for $n\ge1$ is
$$
\binom{n+1}{3}+\frac12\sum_{s=3}^{n}\varphi(s)\binom{n-s+3}{3},
$$
where $\varphi$ is Euler's totient. The proof applies the classical primitive-segment count for grid threshold functions to the two ordered voter classes. It allows any number of shift-minimal winning profiles. Freixas and Kurz [computed these counts through 200 voters](https://arxiv.org/html/1401.8180#S6).

## Verification

* [RepFive](../../lean/RepFive.lean), `MinRep.five_minimum_sum`, proves the four optimal assignments over all nonnegative type weights and integer quotas. It checks the 560 feasible count profiles and distinguishes every pair of proposed classes by an exchange. Each profile comes from choosing the specified number of voters from each group. A type-preserving assignment gives the same score on every coalition of that profile.
* [RepUnique](../../lean/RepUnique.lean), `MinRep.unique_sum_no_least`, proves uniqueness and the absence of a componentwise minimum with individually labelled voters, using the finite subset inequalities in [RepAverage](../../lean/RepAverage.lean).
* The general families, unrestricted strengthening for the five-type family and two-type formula are written proofs. The Python checks exercise the finite examples, integer bounds, certificates and enumeration through 14 voters. They require Python 3.10 or later.

From the repository root run

~~~sh
(cd lean && lake env python3 -B check.py RepFive RepUnique)
python3 -B results/minimum-sum-voting/fixed.py
python3 -B results/minimum-sum-voting/verify.py
python3 -B results/minimum-sum-voting/count.py
~~~
