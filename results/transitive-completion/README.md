# The order of a vertex-transitive completion

[Catalogue](../../README.md) · [Proof](PROOF.md) · [Small orders](SMALL.md) · [Formal scope](FORMAL.md) · [Verifier](verify.py)

**🟡 Partial Lean · Unrefereed · 26 December 2026 UTC**

How many vertices are needed to put a connected $k$-vertex oriented graph inside a vertex-transitive oriented graph? The host may depend on the input. The worst-case minimum is
$$
 (1+o(1))k^2.
$$
This answers [Bošković and Keszegh, Question 4.2](https://arxiv.org/pdf/2610.18600v1#page=21) to leading order. Both ordinary and induced copies have this asymptotic. Almost every tournament needs the full leading constant.

The cyclic upper bound comes from classical difference sets. [OP-297](https://rainwangphy.github.io/aftd-platform/problems/#OP-297) already records a quadratic upper bound. The lower bound here counts the different tournaments a host can display on fixed vertices. Each pair of transposed orbits on ordered pairs supplies at most one binary choice. [Su and Xia, Proposition 6.1](https://arxiv.org/pdf/2611.23641v1#page=18) bounds how many orbit partitions must be considered, even for hosts without a regular automorphism subgroup.

The [proof](PROOF.md) also gives the exponential probability of fitting into a host of order at most $ck^2$ for fixed $0<c<1$, and a sharper one-sided lower bound for a typical tournament. Exact worst-case values in arbitrary orders remain open.

## Verification

[VtOrbitalCount](../../lean/VtOrbitalCount.lean) proves the finite counts for a fixed injection given the stated color and transpose properties. The group arguments, asymptotic estimates and exact small orders are outside Lean.

The [supplement](SMALL.md) gives the ordinary worst-case minima $1,3,5,7,11,15$ through order six. Its finite enumeration can be reproduced with the Python standard library.

```sh
python3 -IB verify.py
```

The same program tests Singer difference sets for eleven primes and orbit counts for 541 image sets. The asymptotic proof is independent of the program.
