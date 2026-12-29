# A ten-cycle with rows at orders 40 and 47

A finite simple graph is saturated here if it has no simple path on eight vertices with nondecreasing degrees, but has one after adding any missing edge and recomputing degrees. Reversal handles nonincreasing paths. A high vertex has degree four, a cubic has degree three and a low has degree two.

**Result.** The [cutoff](CUTOFF.md) gives lower bounds of 58 and 68 edges at orders 40 and 47. Both are attained by ready graphs of maximum degree four whose high vertices form an independent set.

For [Žarko Ranđelović, Problem 15](https://arxiv.org/pdf/2612.26514#page=12) we use the row construction of [the finite estimates](PROOF.md), with a different ten-cycle and hub assignments.

## Construction

Take \(r=4\) or \(5\), with independent hubs \(A_0,\ldots,A_{r-1},B,C\). Take \(r\) disjoint paths of order six indexed cyclically from zero. Join the first vertex of path \(i\) to the last vertex of path \(i+1\). Join the four internal vertices of path \(i\) in order to
\[
\begin{cases}
 A_i,B,C,A_{i-1} & i<3,\\
 A_i,A_i,A_i,A_{i-1} & i\ge3.
\end{cases}
\]
Indices on \(A\) are modulo \(r\). Add a ten-cycle on fresh vertices and attach its vertices in cyclic order to
\[
  -,B,A_0,A_1,A_2,C,-,A_0,A_1,A_2
\]
where a dash means no hub edge. There are no other edges.

Each \(A_i\) takes two outer cubic positions and either two cycle positions or two internal cubic positions. Each of \(B,C\) takes three path positions and one cycle position. The degree counts at two, three, four are \(2r+2,4r+8,r+2\), giving \(n=7r+12, e=10r+18\). A nondecreasing path uses at most one hub, last. Before it the path can use at most two lows then four cubics on the paths, or one low then five cubics on the ten-cycle. Seven is attained.

For completeness the finite insertion proof is [ten_cycle.py](ten_cycle.py), run with `python3 -IBO ten_cycle.py`. For each unordered nonedge the program rebuilds adjacency with that edge included and computes all degrees anew. It starts with all states \((\{v\},v)\). At each step it replaces \((S,v)\) by all \((S\cup\{w\},w)\) with \(w\notin S\) adjacent to \(v\) and \(d(w)\ge d(v)\). Induction by deleting the last vertex gives exactly the sets and endpoints of simple nondecreasing paths of that order. Identical states have identical continuations. The eighth layer is empty initially and nonempty for every insertion. The last column also checks the optional single-label condition at each vertex, namely an eight-path or a seven-path ending there after just its label is raised by one.

| Order | Size | Highs | Original maximum | Insertions passed | Single raises passed |
|---:|---:|---:|---:|---:|---:|
| 40 | 58 | 6 | 7 | 722/722 | 40/40 |
| 47 | 68 | 7 | 7 | 1013/1013 | 47/47 |
