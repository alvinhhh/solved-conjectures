# Six-element pairwise correlation gap

The construction specializes Theorem 3 and Table 1 of Reperta Laboratory and Jehu Lara, *The pairwise independent correlation gap for five elements*, to block sizes 3, 2, 1 and indices 0, 1. The marginal numerators are (99, 99, 99, 95, 95, 117) over 311.

`GapSixSharp.gap_six_witness` combines the following statements.

- The six-site function counts the triples {u,v,w} met by the chosen subset, one triple for each pair across the first two blocks. It is nonnegative, monotone and submodular.
- Every law has expected coverage at most 6. Choosing a whole block with its specified marginal attains 6.
- Every pairwise independent law at the stated marginals has expected coverage at most 1380/311. The pointwise quadratic inequality uses all fifteen distinct pairs. Its positive and negative parts have means 1107957/96721 and 249597/96721. Their difference bounds twice the expected coverage.
- An explicit 28-atom pairwise law attains the bound. Both tables use denominator 580326. The ratio of their expected coverages is exactly 311/230, with positive denominator.

## Interpretation

A subset is a Boolean function on six sites. Observables take natural-number values. `Law` states the properties used of an expectation into an ordered additive range, including cancellation and reflection of order under positive integer scaling. The comparisons allow any common positive mass. In particular, integrating against arbitrary real probabilities satisfies these properties. The file treats them as hypotheses and proves them directly for the two integer tables. The moment equations are cross-multiplied, with all distinct ordered pairs covered.

This establishes the lower-bound witness for G₂(6) and both optimal expectations at these marginals for this function. The file does not define a real supremum over all functions or prove a matching global upper bound.
