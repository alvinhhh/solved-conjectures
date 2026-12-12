# Approximating Shapley–Shubik power with fewer voters

[Catalogue](../../README.md) · [Proof](PROOF.md) · [Lean theorems](../../lean/AEApprox.lean) · [Exact checker](verify.py)

**✅ Fully Lean verified · Unrefereed**

Suppose a set of $k$ voters holds all but $\delta$ of the Shapley–Shubik power in a simple voting game. How accurately can we reproduce the power distribution with just those voters?

Retain any $k$ voters, with $1\le k<n$. A coalition of retained voters wins if **more than half** of its possible extensions by discarded voters win. Ties lose. Write

$$
C_k=2+2\cdot 2^k,\qquad D_k=1+kC_k.
$$

Each retained voter’s power changes by at most $C_k\delta$. The sum of the absolute changes over **all** voters is at most $D_k\delta$, including the loss of $\delta$ on the discarded voters. The coefficients depend only on $k$.

When $D_k\delta<1$, this rule produces a simple game. For every $\delta$, some simple game on the retained voters has total error at most $2D_k\delta$ after extending its power vector by zeros. The proof uses a retained dictator in the large-error case. This distinction matters because literal majority rounding can give a constant game, for example when the only dictator is discarded.

## An example with positive discarded power

In an eight-voter game, a proposal needs voter 1 and at least one other voter. Voter 1 is pivotal unless first in the order, so the discarded voters together have power $1/8$. Keep voter 1 alone. Of the 128 extensions containing voter 1, 127 win, and every extension without voter 1 loses. Rounding gives a dictator. Here $D_1\delta=7/8<1$ and the total error is $1/4$. With seven voters the same example gives $D_1\delta=1$ and error $2/7$.

## Question and earlier work

[Alon and Edelman, Theorem 1.1](https://web.math.princeton.edu/~nalon/PDFS/banz3.pdf#page=3) proved an approximation theorem for Banzhaf power. Sascha Kurz asked for its Shapley–Shubik analogue in [*On the inverse power index problem*, p. 5](https://arxiv.org/pdf/1211.6353v1#page=5) and [p. 14](https://arxiv.org/pdf/1211.6353v1#page=14). The result here answers that question and the **Shapley–Shubik part** of [Question 11 and Conjecture 12](https://arxiv.org/pdf/1405.0823v1#page=6). It makes no claim about the other indices or optimal coefficients.

The rounding rule and its preservation properties appear in [Kurz, Definition 4.8 and Lemma 4.9](https://arxiv.org/pdf/1402.0988v1#page=13). The same paper [leaves the Shapley–Shubik case open](https://arxiv.org/pdf/1402.0988v1#page=27) and examines [special families](https://arxiv.org/pdf/1402.0988v1#page=45). The key estimate here bounds the change in an individual retained voter’s power. It relates each section’s rounding error to the probability that a discarded voter swings the outcome.

To match [Definition 4.11](https://arxiv.org/pdf/1402.0988v1#page=14), use the [counting function in Appendix D](https://arxiv.org/pdf/1402.0988v1#page=42). Deleting the critical voter from a winning coalition leaves the predecessor set used in the proof, with the same factorial coefficient. Thus the aggregate counts are the individual powers. If discarded power is at most $\varepsilon$ times the original total, the coordinate and total estimates follow with quality functions $C_k$ and $D_k$, even for a constant game whose total is zero. For $k=n$ the rule is the identity. These statements concern majority rounding itself. The dictator construction serves only the separate existence claim.

Searches of papers and public repositories on 12 December 2026 located no earlier general solution of the Shapley–Shubik question. Coverage was incomplete and priority remains unconfirmed.

## Verification

[AEApprox.lean](../../lean/AEApprox.lean) proves the majority bounds for monotone Boolean games, simplicity for small discarded power and the existence bound for every simple input. [IVInterpret.lean](../../lean/IVInterpret.lean) identifies the factorial formula with uniform labelled orders for simple games. Lean keeps the original labels and makes the outcome depend only on the retained coalition. The [proof](PROOF.md) explains why deleting null voters preserves the remaining powers. It also discusses constant sections and the known preservation of weighted and complete games. These observations and the counting-function interpretation above are given in the text.

Lean 4.35.0 compiled and replayed 25 modules. The 109 audited declarations use only subsets of `propext`, `Classical.choice` and `Quot.sound`. From the repository root, run the [pinned checker](../../lean/README.md).

```sh
(cd lean && lake env python3 -B check.py AEApprox)
python3 -B results/shapley-rounding/verify.py
```

The Python checker compares factorial and permutation counts on 7,778 labelled monotone games with one through five voters. It tests 30,874 roundings, using initial segments as retained sets by relabelling. All 218 cases meeting the small-tail simplicity condition in this range have zero discarded power. The examples above illustrate the positive-tail case.
