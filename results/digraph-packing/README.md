# Wojda’s digraph packing bound at every order

[Catalogue](../../README.md) · [Proof](PROOF.md) · [Formal scope](FORMAL.md) · [Exact checks](scope.md)

**🟡 Partial Lean · Unrefereed · 26 December 2026 UTC**

Two loopless digraphs of the same order pack if there is a bijection taking every arc of one to a missing arc of the other. Opposite arcs are allowed, with each direction counted separately.

Let $n\ge2m\ge4$. We prove that any two digraphs of order $n$ with at most $n-m$ and $2n-\lfloor n/m\rfloor-1$ arcs respectively pack. Equivalently, the minimum number of arcs in the second graph for which a nonpacking example can exist at first size $n-m$ is
$$
f(n,n-m)=2n-\lfloor n/m\rfloor .
$$
The upper example is Wojda’s family of inward stars against a single high-degree vertex.

[Wojda, Problem 69 (1985)](https://www.sciencedirect.com/science/article/pii/0012365X85901712) asks for this equality. [Konarski and Żak, p. 590](https://opuscula.agh.edu.pl/vol37/4/art/opuscula_math_3731.pdf#page=2) describe earlier special cases and a reported claim for $m=2$. [Cisiński and Żak, Corollary 14](https://arxiv.org/pdf/2612.18481v1#page=22) establish the equality for all sufficiently large orders. The argument here starts at $n=2m$ and uses no unspecified cutoff.

## Proof and checks

At high target degree, an exchange finds a sparse set of positions covering enough arcs for a tree component to be removed. At low degree, fix the neighbors of one reserved position and randomly complete the bijection. Count each coincident arc once and charge an extra unit when both of its endpoint swaps are blocked. An average below two gives a packing after at most one swap.

[ArcRepair.Scheme.packing_of_average](../../lean/ArcRepair.lean) formalizes this last implication, with both arc directions and explicit obstruction tests. The [formal scope](FORMAL.md) explains which hypotheses the written proof supplies. The choice of markers, degree reductions, expected-cost estimates, special cases, and sharpness argument are written.

The optional [verifier](verify.py) checks the arithmetic and finite examples. Run it with Python 3.10 or later using `python3 -IB verify.py` or `python3 -IBO verify.py`.
