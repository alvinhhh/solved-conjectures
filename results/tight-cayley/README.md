# Tight induced embeddings in abelian Cayley graphs

[Catalogue](../../README.md) · [Proof](PROOF.md) · [Certificates](CERTIFICATES.md) · [Lean theorem](../../lean/TightGraph.lean)

**✅ Fully Lean verified · Unrefereed · 29 December 2026 UTC**

[Problem 5 of Fokam Souop and Bitjoka](https://arxiv.org/pdf/2611.38617v1#page=21)
asks which connected regular graphs occur as the visible part of a tight
abelian Cayley graph. The [recognition theorem](PROOF.md) gives a finite
test on the input graph for each host degree.

Write $n$ for the number of vertices, $k>0$ for their common degree
and $d$ for the host degree. Tightness requires the host order $N$ to
satisfy $N>n$ and $(N-n)d=n(d-k)$. Only $k<d\le\min(n,2k)$ with
$d\mid nk$ can work.

* **Below $2k$**, label the directed edges, pairing reverse labels by
  an involution. Two visible sides of a square can force two missing
  steps to have the same endpoint. These identifications recover the
  entire boundary. Check the incidences and test whether pairs of
  translations commute on the original vertices.
* **At $2k$**, the graphs are precisely the abelian Haar graphs.
  A certificate consists of perfect matchings between two parts whose
  permutations commute after identifying the parts by one matching.
  In every such embedding the omitted vertices form an index-three
  coset. This includes even host orders.

Verification takes $O(nd^2)$ time for a given certificate. Searching for
the certificate can take longer. The tests concern equality at each
actual degree. [Section 1](PROOF.md#1-disjoint-missing-directions)
explains the additional comparison with a numerical minimum over a
range of degrees.

## Further consequences

* [Fixed labels](COMPLETIONS.md) have one completion below the endpoint
  and exactly $n/2$ at the endpoint, up to equivalence fixing the input
  pointwise and preserving every direction.
* [Without four-cycles](NO-SQUARE.md), the only possible pairs below
  the endpoint are $(k,d)=(2,3)$ and $(4,6)$. Both occur.
* [Cubic graphs](CUBIC.md) have a four-layer description at degree four
  and the matching test at degree six. Degree five is impossible.
* [Prime-length covers](ELEMENTARY.md) with $d-k$ repeated zero
  shifts force $d=k+1$. [Composite lengths](COMPOSITE.md) give a
  restriction for every prime in the reduced denominator of the
  omitted density. A [cyclic family](SHARPNESS.md) shows why the
  balanced projection may need arbitrarily high order. For a cyclic
  primary subgroup, [a further restriction](CYCLIC-BOUND.md) and
  [an exact count](THRESHOLD.md) describe the threshold cases.
* In a [connected host](COMPONENTS.md) the input is automatically
  connected below $2k$. At $2k$, allowing $t$ components of order $2h$
  gives [$(t-1)!\,h^t$ connected completions](ORBIT-COUNT.md) for
  successful fixed labels.

## Lean verification

The main theorem [`TightCayley.problem_five`](../../lean/TightGraph.lean)
proves both implications from the numerical equality and the definition
of an induced embedding. Its hypotheses are a finite nonempty vertex
type, connectivity and regularity of positive degree. The embedding
and label definitions themselves require an undirected simple graph.
The right side uses only directed edge labels and the
[two finite tests](../../lean/TightRecognition.lean).

[The explicit reconstruction](../../lean/TightConcrete.lean) uses the
quotient of missing steps by the [square relation](../../lean/TightStubs.lean).
[Uniqueness](../../lean/TightTable.lean) is for fixed labels.
[The matching construction](../../lean/TightTriple.lean) produces a
group and an induced realization from normalized matchings.
[Further theorems](../../lean/TightSolution.lean) give the degree bounds,
the index-three fiber in every endpoint realization and the two possible
strict degree pairs in the absence of four-cycles.

For fixed labels and a connected input with $d>k$,
[the count theorem](../../lean/TightEnumeration.lean) gives zero classes
if the test fails, one in the successful strict case and $n/2$ in the
successful endpoint case. [Its equivalence relation](../../lean/TightClasses.lean)
fixes the visible vertices and respects every named move.
[The prime bound](../../lean/TightPrimeGraph.lean) rules out $d=5$ for
cubic inputs. When only the host is connected, Lean also proves
[connectivity below the endpoint](../../lean/TightDetour.lean) and
[the index-three fiber at equality](../../lean/TightGlobal.lean).

The cyclic refinement, cycle and quartic structure, positive cubic
classification, composite restrictions, sharp examples, disconnected
classification and count, running time and numerical comparison between
degrees are written proofs.

## Examples and checks

From the repository root, run `(cd lean && lake env python3 -B check.py TightSolution TightEnumeration)`.
For the examples, use Python 3.10 or later in this directory.

```sh
python3 -IB verify.py
python3 -IB families.py
python3 -IB extensions.py
python3 -IB connected.py
python3 -IB threshold.py
```

[The verifier](verify.py) also reads a [JSON certificate](CERTIFICATES.md).
The other checks cover the cycle and quartic constructions, group
extensions, prime layers, planar tilings, connected completion counts
and balanced projections. The last script compares the predicted sets
with direct enumeration for every qualifying connected cyclic host
through order 24 and four additional cases. These finite checks include
rejection tests.
