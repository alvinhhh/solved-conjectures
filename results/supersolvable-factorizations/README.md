# Complete factorizations of supersolvable groups

[Catalogue](../../README.md) · [Proof](PROOF.md) · [Lean theorem](../../lean/DisjointAnswer.lean) · [Finite examples](verify.py)

**✅ Fully Lean verified · Unrefereed · 12 December 2026 UTC**

## Question and answer

Mikhail Kabenyuk, [*Complete factorizations of finite groups*, arXiv:2311.07061v2, Question 7, p. 8](https://arxiv.org/pdf/2311.07061v2#page=8), asks whether the [nilpotent theorem on p. 2](https://arxiv.org/pdf/2311.07061v2#page=2) extends to all finite supersolvable groups.

**Yes.** Suppose $G$ is a finite supersolvable group, $k\ge3$, and $m_1,\ldots,m_k>1$ are integers with product $|G|$. There exist pairwise disjoint subsets $B_i\subseteq G$ of sizes $m_i$ for which multiplication, in the prescribed order, is a bijection

$$
B_1\times\cdots\times B_k\longrightarrow G.
$$

In fact, in **any** finite group, every ordered factorization with these size conditions can be turned into a disjoint one by translating its blocks. The translates can use both left and right multiplication. Consecutive multipliers cancel, preserving unique products. For a triple, two potential obstructions can be made to forbid the same shift. That saves the one choice needed even for three two-element blocks.

## Sources and scope

* [Chin, Wang and Wong (2023)](https://doi.org/10.1016/j.jalgebra.2023.03.027) treat the abelian case. [Kabenyuk](https://arxiv.org/pdf/2311.07061v2#page=2) proves the nilpotent case and gives other sufficient conditions.
* The existence of ordinary factorizations in the supersolvable case is known. See [Kabenyuk, *Factorizations of finite groups*, Lemma 4.2, p. 10](https://arxiv.org/pdf/2102.08605v6#page=10), who also cites [Hooshmand (2021), Theorem 2.1](https://doi.org/10.1080/00927872.2021.1884254). We include a formal proof of that step.
* Two-sided transformations preserving ordered factorizations are standard for logarithmic signatures. See [Pavol Svaba, §2.3.1, printed p. 12](https://duepublico2.uni-due.de/servlets/MCRFileNodeServlet/duepublico_derivate_00028110/svaba_dissertation.pdf#page=26). Here the outer shifts are free. The extra assertion is that the shifts can be chosen to separate every pair of blocks at once.

The cited papers, searches for later work, and public solution repositories checked through 12 December 2026 UTC yielded no earlier resolution of Question 7. Literature and repository coverage is incomplete.

## Verification

[`lean/DisjointAnswer.lean`](../../lean/DisjointAnswer.lean) proves `DisjointFactors.supersolvable`. [DisjointCover](../../lean/DisjointCover.lean) proves `disjoint_translation` for every supplied ordinary factorization with the required sizes. [DisjointBasic](../../lean/DisjointBasic.lean) defines supersolvability via a tower of epimorphisms with prime-order kernels. The proof explains the equivalence with a normal series with cyclic factors. A choice is a list of group elements, one from each respective block. `UniqueProducts` asserts existence and uniqueness of that list for every target.

Use the [pinned Lean setup](../../lean/README.md), Lean 4.35.0. The check rebuilds and kernel-replays 12 modules and audits 27 declarations. The axiom audit permits only `propext`, `Classical.choice` and `Quot.sound`. From the repository root run

```sh
python3 -B results/supersolvable-factorizations/verify.py
cd lean
lake exe cache get
lake env python3 -B check.py DisjointAnswer
```

The Python examples check the construction directly on small multiplication tables, including all ordered two-element triples in the five groups of order eight. The proof uses no finite enumeration.

AI systems found and formalized the separation argument and independently checked it against the source.
