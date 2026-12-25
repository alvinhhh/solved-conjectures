# Local monotonicity of raw voting scores

[Catalogue](../../README.md) · [Proof](PROOF.md) · [Lean theorem](../../lean/CostAnswer.lean) · [Finite checks](verify.py)

**✅ Fully Lean verified · Both conjectures · Unrefereed · 25 December 2026 UTC**

How much weight must a blend give the raw Banzhaf score to keep the raw Public Good score from reversing a dominance comparison? With at most $n\ge2$ voters, the sharp threshold for weighted games is
$$
\max\left\{0,\frac{n-3}{n-1}\right\}.
$$
The threshold is unchanged if the complement of every losing coalition must win. The statement covers every real blending coefficient from the threshold through one.

## Question and prior results

Josep Freixas and Sascha Kurz state [Conjecture 1 on p. 17](https://arxiv.org/pdf/1411.0944v1#page=17) and the [strong-game version on p. 20](https://arxiv.org/pdf/1411.0944v1#page=20) of *The cost of getting local monotonicity* ([journal article](https://doi.org/10.1016/j.ejor.2015.11.030)). Their Lemma 8 already gives the matching lower bound. The upper proof counts coalitions on which substituting a dominant voter changes the outcome. It applies to any dominant pair in a simple game.

Two further written results establish sharpness of the lower bounds in Lemmas 11 and 13 of the same paper. For proper weighted games the cost is $\max\{0,(n-4)/(n-2)\}$ for $n\ge3$, with cost zero for two voters. For constant-sum weighted games the cost is $\max\{0,(n-5)/(n-1)\}$ for $n\ge2$. The [proof](PROOF.md) gives both arguments. These two extensions lie outside the Lean claim. All calculations use the raw scores.

A bounded search through 25 December 2026 found earlier local monotonicity results for different pairs of indices. No prior proof of these two conjectures was located. Priority remains unconfirmed.

## Verification

[CostGames.conjecture_one](../../lean/CostAnswer.lean) proves both least-threshold statements. [CostMix](../../lean/CostMix.lean) defines the classes and quantifies over real quotas, nonnegative real weights and all electorate sizes up to the specified bound. [CostUpper](../../lean/CostUpper.lean) gives the counting inequalities and [CostLower](../../lean/CostLower.lean) counts the sharp example.

Run the [pinned checker](../../lean/README.md) from the repository root.

~~~sh
(cd lean && lake env python3 -B check.py CostAnswer)
python3 -B results/local-monotonicity/verify.py
~~~

Lean 4.35.0 checked and replayed five modules and 65 named declarations. Their dependencies on axioms are subsets of `propext`, `Classical.choice` and `Quot.sound`. The finite checker examines all 7,768 labelled simple games through five voters, bounded families and a deterministic sample of weighted games, and sharp examples through twelve voters. It tests all four classes.
