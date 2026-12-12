# Knapp’s conjecture on the Tutte convolution of interval greedoids

[Catalogue](../../README.md) · [Proof](PROOF.md) · [Lean theorems](../../lean/KnappAnswer.lean) · [Finite check](verify.py)

**✅ Fully Lean verified · Unrefereed · 11 December 2026**

**Question.** In his [2018 Brunel thesis](https://bura.brunel.ac.uk/handle/2438/15891), Christopher N. Knapp asks whether the following identity forces a finite interval greedoid $G$ on $E$ to be a matroid. See [Theorem 4.3.1 and Conjecture 4.3.4, printed pp. 139–142](https://bura.brunel.ac.uk/bitstream/2438/15891/1/FulltextThesis.pdf#page=140).

$$
T_G(x,y)=\sum_{A\subseteq E} T_{G|A}(0,y)\,T_{G/A}(x,0).
$$

**Answer.** Yes. Even equality as polynomials in $x$ at $y=1$ suffices. The hypothesis concerns $G$ alone. No identity on its other minors is required.

**Key idea.** At $y=1$, the coefficients in powers of $x-1$ count feasible sets by size. First compare the highest coefficient. It forces the elements that are feasible on their own to carry the entire rank. They form a matroid under restriction. If some other element can occur in a feasible set, consider the least rank at which such an element can first be added. At that rank a signed sum over subsets reduces to a sum over flats of this matroid. Each summand is nonnegative and at least one is positive. This rules out equality.

## Which contraction?

For a possibly infeasible $A$, choose a maximal feasible subset $B$ of $A$. Contract $B$ and delete the remaining elements of $A$. Thus a subset $D$ of $E\setminus A$ is feasible in $G/A$ precisely when $B\cup D$ is feasible in $G$. See [Knapp, §1.3, pp. 17–18](https://bura.brunel.ac.uk/bitstream/2438/15891/1/FulltextThesis.pdf#page=18). The proof works for every choice of these bases.

This convention matters even on two elements. Take the feasible sets $\varnothing,\{a\},\{a,b\}$ and let $A=\{b\}$. Contracting $A$ as above leaves $a$ of rank one. By contrast, the formula $\rho(A\cup\{a\})-\rho(A)$ gives two. The two operations therefore produce different convolutions.

## Prior work and scope

- [Kook, Reiner and Stanton (1999), Theorem 1](https://arxiv.org/abs/math/9712232) prove the full identity for matroids. Knapp asks for the converse among interval greedoids.
- [Backman and Lenz, Theorem 4](https://arxiv.org/pdf/1602.02664v3#page=3) prove a general convolution for ranked sets with multiplicities. Their contraction uses $\rho(A\cup D)-\rho(A)$. The example above explains why that theorem leaves Knapp’s question open.
- [Knapp, Theorem 1.3.13](https://bura.brunel.ac.uk/bitstream/2438/15891/1/FulltextThesis.pdf#page=20) gives the matroid criterion using feasible singletons. His [§4.3](https://bura.brunel.ac.uk/bitstream/2438/15891/1/FulltextThesis.pdf#page=140) studies contraction ranks and a numerical specialization. The present argument retains one indeterminate. It gives no conclusion from equality at the single point $(2,2)$.

**Literature check, 12 December 2026 UTC.** Searches before and after the proof covered the thesis, the [2025 journal article on computational complexity](https://www.combinatorics.org/ojs/index.php/eljc/article/download/v32i3p3/pdf/), related convolution formulas, indexed citations, arXiv, mathematical forums, public repositories and the [reference catalogue](https://github.com/1337isnot1337/solved-conjectures). Terms included the thesis title, “Knapp”, “Conjecture 4.3.4”, “interval greedoid”, “Tutte convolution”, “ranked set” and “Kook Reiner Stanton”. We found no earlier resolution. Recent and unindexed work may be missing.

## Verification

[KnappCore](../../lean/KnappCore.lean) defines interval greedoids, feasibility and ranks. [KnappAxioms](../../lean/KnappAxioms.lean) derives accessibility from the original axioms and constructs a mathlib matroid from heredity. [KnappSource](../../lean/KnappSource.lean) computes each contraction rank directly from its feasible family and proves its relation to the chosen basis. [KnappPolynomial](../../lean/KnappPolynomial.lean) specializes the polynomial identity. The coefficient argument ends in [KnappConclusion](../../lean/KnappConclusion.lean).

The two [final theorems](../../lean/KnappAnswer.lean) are `Knapp.conjecture_4_3_4` for the bivariate identity over the integers and `Knapp.at_one` for the weaker univariate hypothesis. Each concludes that a matroid exists on the same finite ground set with exactly the given feasible sets as independent sets. The classical reverse implication is cited above.

After fetching the [pinned dependencies](../../lean/README.md), run from the repository root

```sh
(cd lean && lake env python3 -B check.py KnappAnswer)
python3 -B results/knapp-convolution/verify.py
```

The first command rebuilds the 15 modules with Lean 4.35.0, checks all 74 registered declarations for axiom dependencies and replays every module in Lean’s kernel. The permitted axioms are `propext`, `Classical.choice` and `Quot.sound`.

The second command independently enumerates every labelled set family containing the empty set for ground sizes zero through four. For size $n$ it makes each of the $2^n-1$ nonempty subsets independently present or absent. Of 32,907 families, 1,804 are interval greedoids. The checker compares every choice of contraction basis, then computes the two polynomials at $y=1$ directly. They agree exactly for the 92 matroids. The general proof uses no finite enumeration.

AI systems developed and formalized the proof and performed independent checks.
