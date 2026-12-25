# How long can a shortest voting certificate be?

**✅ Fully Lean verified · Unrefereed · 25 December 2026 UTC**

**There is no constant bound.** For every $r\ge 3$, a weighted game with $r^2+1$ players and no dummies has a least desirable player $g$, fails almost homogeneity, and has shortest $g$-certificate of length exactly $r$. This answers [Kvasov and Slinko, §3, p. 11, after Corollary 11](https://arxiv.org/pdf/2612.30266v1#page=11).

Arrange the ordinary voters in a square. Equal player counts force both sides of any certificate to use only whole rows and columns. A bonus makes one row indispensable on the left and forbidden on the right. Each of its $r$ cells must be covered by a different column on the right.

[Proof and sources](PROOF.md) · [Lean theorem](../../lean/VoteAnswer.lean) · [Definitions](../../lean/VoteModel.lean) · [Finite checks](verify.py)

## Verification

`RigidVote.exact_length` and `RigidVote.no_constant` give the construction and answer the question. The proof includes the integer weights, absence of dummies, exclusion of all real almost homogeneous representations at $g$, and both certificate bounds. A separate written consequence shows that no single fixed weighted game detects every failure by substitution.

From the repository root, following the [pinned Lean setup](../../lean/README.md), run

```sh
(cd lean && lake env python3 -B check.py VoteAnswer)
python3 -IB results/long-certificates/verify.py
```

The Python 3.10+ check uses an alternative integer encoding. It exhausts the cell coalitions for $r=3,4$, checks all eligible pairs of line multisets up to the predicted shortest length, tests substitutions and samples larger orders. The proof needs no enumeration.
