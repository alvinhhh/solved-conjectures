# Rank and disappearance of periodic classes

[Statement](README.md) · [Graph argument](upper.md) · [Upper-bound certificate](BALANCE.md) · [Formal theorem](../../lean/TraceOrders.lean)

Unrefereed. The theorem `RationalPower.Circuits.order_bounds` supplies two inequalities used by the [upper-bound certificate](../../lean/PowerConclusion.lean).

Write $C(j)$ for the number of distinct length-$j$ factors of a word $w$ of length $n$, and $b(j)=C(j+1)-C(j)$. In particular $C(0)=1$ and $C(n+1)=0$. Consider a finite list of triples $(p,e,X)$ on a linearly ordered alphabet satisfying the following conditions.

* The sequence $X$ has positive least period $p$.
* No shifts of sequences from two different list positions agree forever.
* For each offset $0\le a<p$, the length-$e$ window of $X$ at $a$ occurs in $w$.

The indices distinguish different classes even when their periods and endpoints coincide. Write $k(j)$ for the number of positions with $p\le j<e$. The conclusions are

$$
k(j)\le 1+b(j)\quad (0\le j\le n),\qquad
b(i)<0\ \Longrightarrow\ k(j)=0\quad(0\le i\le j\le n).
$$

The second conclusion applies even when a class would first become active after $i$.

## Proof

At order $j$, the vertices are the distinct length-$j$ factors and each length-$(j+1)$ factor joins its prefix to its suffix. The successive windows of $w$ visit every vertex, giving [connectivity](../../lean/TraceGraph.lean). If $j<e$, periodicity and taking prefixes of endpoint windows give a closed walk through these edges. This requires no comparison between $p$ and $j$.

For an active class, start the walk at the [least cyclic rotation](../../lean/TraceRotate.lean) of its period. Among the remaining active classes choose one with largest period $p$. Its first edge is [absent from every other remaining walk](../../lean/TraceDistinct.lean). A second walk of the same period sharing this edge would give equal shifted sequences. A shorter period $q$ would make the first $p-q$ letters agree with the rotation by $q$. Strict minimality would then make the final $q$ letters smaller than the initial $q$ letters, contradicting minimality against the rotation by $p-q$.

Deleting this edge preserves connectivity because it lies on a closed walk. [Repeat the deletion](../../lean/TraceRank.lean) once per active class. The remaining connected graph needs at least $C(j)-1$ edges, proving the first conclusion. For the second, any class with $e>i$ would already provide a closed walk at order $i$. Deleting one edge would leave a connected graph and force $C(i+1)\ge C(i)$, a contradiction.

## Scope

The proof uses only the windows at length $e$. When $e$ is the first order of failed visibility in the [written proof](upper.md), those windows are available by visibility at $e-1$. The [covering list](../../lean/WheelTable.lean) supplies these windows at every order below each endpoint. [WheelLive](../../lean/WheelLive.lean) applies the rank bound to the active set directly, without identifying periods or endpoint pairs. [WheelSchedule](../../lean/WheelSchedule.lean) and [WheelEnding](../../lean/WheelEnding.lean) supply the two remaining estimates.

For the graph theorem run `python3 check.py TraceOrders` in the repository's `lean` directory with the pinned Lean 4.35.0 toolchain.
