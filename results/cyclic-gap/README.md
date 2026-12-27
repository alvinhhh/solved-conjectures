# Cyclic hosts can be polynomially larger

[Catalogue](../../README.md) · [Proof](PROOF.md) · [Verifier](verify.py)

**🟡 Partial Lean · Unrefereed · 27 December 2026 UTC**

Restricting an induced Cayley host to a cyclic group can cost an unbounded factor. For every sufficiently large $n$ there is a connected $n$-vertex graph $X$ with
$$
                  \eta_{\rm cyc}(X)/\eta(X) \gg n^{1/4}.
$$
Here $\eta$ minimizes the host order over finite abelian groups and $\eta_{\rm cyc}$ minimizes it over cyclic groups.

This answers [Fokam Souop and Bitjoka, Problem 7](https://arxiv.org/pdf/2609.01486v3#page=21) and the same question in [their follow-up, Problem 4](https://arxiv.org/pdf/2611.38607v1#page=15). It appears as [Problem 6 in the original version](https://arxiv.org/pdf/2609.01486v1#page=19) and as [OP-2597](https://rainwangphy.github.io/aftd-platform/problems/#OP-2597).

Take a random Cayley graph on $\mathbb F_2^r$ of order $N=2^r$. It has $\eta=N$. With probability $1-2^{-\Omega(N)}$, every abelian host $H$ of order $m$ satisfies
$$
                   N^5\le432\,m^4\,|H[2]|,
$$
where $H[2]$ is the kernel of doubling. In a cyclic group that kernel has at most two elements.

The proof asks whether an ordered pair's difference in the host determines its original difference. If this works for three quarters of the pairs, additive counting gives the bound directly. Otherwise a small subset of vertices witnesses conflicting predictions in many rows. Each conflict forces equality of two random bits. Counting only the restrictions to small subsets makes the probability estimate possible.

## Related results

[Babai and Sós](https://real.mtak.hu/110564/1/1-s2.0-S0195669885800019-main.pdf) studied universal induced embeddings and counting obstructions. The examples here have the smallest possible abelian host at powers of two. The question is how much the restriction on the group costs for those same graphs. On the additive side, [Sanders, Proposition 1.4](https://arxiv.org/pdf/1804.03192v2#page=3) bounds additive coincidences for graphs of injections, and [his later Proposition 2.2](https://arxiv.org/pdf/1901.03109v2#page=3) compares sumsets with dilates. The [proof](PROOF.md) includes a direct count for the difference sets needed here.

## Verification

[CayleyEnergy](../../lean/CayleyEnergy.lean) proves the difference-set inequality for two injective coordinate maps. [CayleyDense](../../lean/CayleyDense.lean) counts common partners. [CayleyPrediction](../../lean/CayleyPrediction.lean) combines them in `CayleyPrediction.host_bound`. It proves the displayed host inequality from an injection and a function correctly predicting at least three quarters of all ordered differences. The sampling, probability, graph interpretation and all-orders extension are written proofs.

The standard-library [verifier](verify.py) enumerates all injections fixing zero from the four-element Boolean group to eight specified groups of orders four through eight, and selected larger examples. It checks the encoding, the predictor with two tie rules, and the components controlling allowed adjacency bits. These finite checks are independent of the asymptotic proof.

```sh
python3 -IB verify.py
```
