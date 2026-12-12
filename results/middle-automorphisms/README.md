# Middle inner mappings in every loop isotope

[Catalogue](../../README.md) · [Proof and multiplication rule](PROOF.md) · [Lean theorem](../../lean/Universal.lean) · [Table check](verify.py)

**✅ Fully Lean verified · Unrefereed · 11 December 2026**

**Problem 7.3 has an affirmative answer.** There is a loop of order 256 in which the inverse of a product can differ from the product of the inverses in reverse order. Yet in every loop isotope, each map taking $y$ to the unique $z$ with $xz=yx$ is an automorphism. The products in that equation are those of the isotope.

The loop has two-sided inverses. For elements labelled 1 and 2 the two sides of the antiautomorphic inverse property (AAIP) are 247 and 119. The construction makes no claim about the least possible order.

## Question and prior work

Riley Britten, Michael Kinyon, Kenneth Kunen and J. D. Phillips, [*Loops with universal and semi-universal flexibility*](https://doi.org/10.4064/bc129-2), Banach Center Publications **129** (2025), 35–49. See Problem 7.3 and its preceding paragraph in the [author manuscript, p. 13](https://euclid.nmu.edu/~jophilli/uflex.pdf#page=13) and [arXiv manuscript, p. 12](https://arxiv.org/pdf/2312.06061v1#page=12).

In Example 3.5 the middle maps are automorphisms in the given loop, but one isotope fails flexibility. An automorphic middle map $T_x$ fixes $x$, so $T_x(xy)=xT_x(y)=yx$, which gives $(xy)x=x(yx)$. Consequently Example 3.5 lacks the universal property. Example 5.3 gives universal flexibility, a weaker requirement. The [formalization of the examples](https://github.com/google-deepmind/formal-papers-2023/tree/07aeb63067d9f2b6e2e31b0f56f66747f4ec7bfc/arxiv/2312.06061) concerns the original paper.

On 11 December 2026 (Pacific time), searches covered the article, author pages, citations, public problem lists, arXiv, OpenAlex, DataCite, Zenodo, GitHub and the [reference catalogue](https://github.com/1337isnot1337/solved-conjectures/tree/080f6dbb8651f7b48dcdc600b2a7ac0d657a94d5). Search terms included *middle automorphic*, *middle inner mappings*, *isotopes*, *universal flexibility*, *AAIP* and spelling variants of *antiautomorphic*. No earlier resolution was found. Some texts were inaccessible, and priority remains unconfirmed.

## Verification

[The finite comparison](../../lean/Fiber.lean) fixes the first two bits of five inputs. This leaves 1,024 cases, each checked by kernel reduction. [The evaluation theorem](../../lean/Sound.lean) proves that the resulting expressions agree for every choice of the remaining bits. [The loop laws](../../lean/Loop.lean) include unique division, common inverses and the failed identity. [BKKP73.problem73](../../lean/Universal.lean) quantifies over arbitrary loop operations related by three bijections and proves both bijectivity and multiplicativity of each middle map.

The final theorem uses only `propext` and `Quot.sound`. The four modules passed a clean Lean 4.35.0 build, axiom audit of 25 declarations and kernel replay.

The independent table check uses Python 3.10 or later. It inverts rows and columns, tests all 65,536 ordered pairs for AAIP, and performs 31,744 affine comparisons. The [proof](PROOF.md) explains why these comparisons suffice.

From the catalogue root, with the [pinned Lean environment](../../lean/README.md), run

```sh
python3 -B results/middle-automorphisms/verify.py
(cd lean && lake env python3 -B check.py Universal)
```

AI systems constructed the loop, formalized the universal identity and independently checked the statement and multiplication table.
