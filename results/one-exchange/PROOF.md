# One exchange under two update models

[Question, prior work and verification](README.md)

For a fixed number $k$ of centers, the proportional fairness test compares every group of at least $\lceil n/k\rceil$ current voters with every feasible alternative. We allow one new center at each update.

1. **[A deterministic policy for insertions](SPARSE.md)** proves factor 126 with one exchange at the current quota, along with necessary and sufficient conditions on the feasible sites. The [Lean proof](../../lean/GrowingAnswer.lean) makes the online choices before quantifying over streams. The [earlier proof by matching](INSERTIONS.md) is included separately.
2. **[A lower bound for atomic replacements](REPLACEMENTS.md)** forces the only exchange in a remote region, leaving fewer voters in a nested graph whose centers cannot be increased. It proves an unbounded worst-case factor even at quota two.

The distinction is that a single replacement may remove a voter in one region while requiring a new center in another. The construction for insertions uses the absence of departures.
