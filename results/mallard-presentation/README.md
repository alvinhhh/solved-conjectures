# A minimal presentation for Mallard monoids

[Proof](PROOF.md) · [Lean conclusion](../../lean/MallardAnswer.lean) · [Finite checks](verify.py)

**✅ Fully Lean verified · Unrefereed · 15 December 2026 UTC**

## The conjecture

In [Remark 6 on pages 24–25](https://vadim.sdsu.edu/reu/2023-3.pdf#page=24) of *t-Delta Sets of Numeric Semigroups* (SDSU, 2023), Sogol Cyrusian, Alex Domat, Eric Ren and Mayla Ward propose a minimal presentation for the Mallard monoids from §2.5. They explicitly describe the presentation as conjectural.

Take the first $n$ odd primes in descending order, let $P$ be their product, and write $s_i=P/q_i$ for the complementary products. The generators are $2s_i$ together with $F=(n-1)P-\sum_i s_i$ from equation (6). For $n\ge3$ the list in the [proof](PROOF.md) **is a minimal presentation**. The conclusion holds for arbitrary pairwise coprime odd $q_i\ge3$ in any order. The natural two-factor case has a redundant relation at degree 30 for $\langle6,10,7\rangle$. The one-factor expression gives $F=-1$ and supplies no numerical semigroup.

**Reading the display.** Several prime indices and one subtraction in equation (17) are incomplete or inconsistent. We index by the omitted prime, following the fully expanded [Example 2.5.3, pp. 25–26](https://vadim.sdsu.edu/reu/2023-3.pdf#page=25). The extra multiple in the first relation goes into one chosen coordinate $c$ with coefficient $(n-2)q_c$. In the relation with two copies of $F$ and one old unit $i$, the opposite vector has entry zero at $i$ and entries $q_j-1$ elsewhere. The example uses $(11,7,5,3)$ and puts the extra multiple at the last coordinate. The result applies to every single choice. Including all choices at once would introduce redundancy. The numerical evaluation in (21) uses $3\cdot1155-886=2579$, in agreement with equation (6) and the generator list.

For context, these generators are indeed minimal for $n\ge3$. The complementary products have gcd one by pairwise coprimality, and the odd last generator then gives gcd one for the doubled list. The bound $3s_i\le P$ gives $F\ge P>s_i$. Parity prevents representing $F$ by the old generators. A representation of $2s_i$ by other generators could not use two copies of $F$ and could not use just one. Reducing modulo $q_i$ excludes a representation by the remaining doubled generators.

## Relation to earlier work

The complementary products alone form the classical [single-Betti family of García-Sánchez, Ojeda and Rosales](https://arxiv.org/pdf/1203.4138#page=5). Their pure-packet relations form the path in this presentation. [Şahin’s lifting construction](https://doi.org/10.1017/S0004972718000400) also explains scaling the older generators by two with an odd generator retained. Here the issue is the full list after adjoining the generator from equation (6), including necessity of each mixed relation and the boundary case. The argument proves generation and minimality directly. A targeted literature and repository search through 15 December 2026 UTC located no earlier treatment of this exact conjecture. Coverage is incomplete.

## Verification

[The definitions](../../lean/MallardBasic.lean) use finite paths of relation applications with arbitrary nonnegative common contexts. [The product theorem](../../lean/MallardProducts.lean) checks the arithmetic hypotheses. [The final theorem](../../lean/MallardAnswer.lean) proves the equivalence between being a minimal presentation and $n\ge3$ for $n\ge2$. The elementary gcd and minimal-generator observations above are background. No theorem about Frobenius numbers is needed as an input.

The Lean 4.35.0 replay audits 39 named declarations in seven modules with only `propext`, `Classical.choice` and `Quot.sound` permitted. Run from the repository root

```sh
python3 -B results/mallard-presentation/verify.py
cd lean
lake exe cache get
lake env python3 -B check.py MallardAnswer
```

The finite checker compares complete fibers with reachability under the given relations. It also deletes each relation in turn and tests whether its endpoints remain connected. It covers 28 lists, including composite factors and different choices of the extra coordinate.
