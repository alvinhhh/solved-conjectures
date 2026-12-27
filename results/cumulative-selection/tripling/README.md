# A 10/3-competitive order for decreasing rewards

**✅ Fully Lean verified · Unrefereed · 24 December 2026 UTC**

**Question.** With all reward sequences known and the stopping time unknown, how closely can a single order compete with the best order for each stopping time? Born, Disser, Stahlberg and Thelen ask to narrow the gap $(8/5,7]$ for decreasing rewards in [*Cumulative Incremental Maximization of Decreasing Sequences*, §1.1](https://arxiv.org/pdf/2612.24552v1#page=2).

**Answer.** The upper bound falls from $7$ to $10/3$. At step $i$, take a remaining item with the largest total reward during steps $i$ through $3i-1$, stopping the sum at the end of the table. Every choice among ties works.

The [proof](PROOF.md) bounds the reward missed before each item enters the chosen order. The main difficulty is a stopping time that cuts through many of the windows used to make the choices. A comparison of weighted prefix sums controls this loss for every stopping time together.

## Scope and prior work

The paper's Theorem 1.1 gives factor $7$ by concatenating optimal solutions on successively larger blocks. Its Proposition 1.2 proves a lower bound exceeding $4.954$ for that algorithm. The new rule makes one choice at a time. Theorem 1.3 of the paper excludes $8/5$ for all algorithms. The optimal constant remains open.

Searches through 24 December 2026 included arXiv listings, citation records, repositories and preprint metadata. We found no earlier improvement for the same cumulative, decreasing model. Citation coverage for this recent preprint is limited. Priority is unconfirmed.

## Verification

[TriplingAnswer](../../../lean/TriplingAnswer.lean) proves `Tripling.decreasing_selection` for an arbitrary finite nonempty item type with nonnegative real rewards weakly decreasing on the supplied interval. The theorem produces one order before quantifying over every comparison permutation and every positive horizon through the number of items. `Tripling.greedy_bound` covers all orders satisfying the rule. The comparison is by multiplication, so it also covers zero payoffs. The empty instance has no positive horizon.

The Lean proof includes existence, the reward comparisons and all prefix inequalities. The quadratic arithmetic operation count is explained in the written proof. To replay from the repository root, run

```sh
cd lean
lake exe cache get
lake env python3 -B check.py TriplingAnswer
```

The optional [exact checker](verify.py) covers all 3,304 multisets of up to four decreasing rows on the corresponding horizon with rewards in $\{0,1,2\}$. It checks all tie choices against all permutations, all 19,900 capacity prefixes through $K=200$ and the polynomial identities in the induction. Run `python3 -IB results/cumulative-selection/tripling/verify.py` from the repository root.
