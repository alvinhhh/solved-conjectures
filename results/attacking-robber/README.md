# A triangle-free graph where the attacking robber doubles the team

**✅ Fully Lean verified · Unrefereed · 24 December 2026 UTC**

[Brendle, Lacaze-Masmonteil and Ueckerdt, Question 7.1](https://arxiv.org/pdf/2612.35905v1#page=29) asks whether the doubling bound can be tight without triangles.

**Yes, for every positive integer $k$.** There is a finite connected triangle-free graph with ordinary cop number $k$ and attacking cop number $2k$. The [proof](PROOF.md) uses $k$ coordinate lines at each point. If a line has too little protection, the robber can either attack directly or escape along one of $4k$ branches. Flipping separate bits for the branches limits each cop away from the principal guard positions to two threats.

The paper proves equality when triangles are allowed. The construction here also answers the girth-four part of [Brendle's earlier Question 6.1](https://algo.iti.kit.edu/_media/teaching/theses/ba-brendle-25.pdf#page=61). It leaves arbitrarily large girth open. The argument is independent of any finite search. No earlier proof for all $k$ subject to this girth condition was found in a bounded search.

## Formal statement

[`Backup.question_7_1`](../../lean/BackupAnswer.lean) quantifies over every $k\ge1$. It supplies a finite vertex type and a connected simple graph, excludes all triangles and proves both exact team sizes.

* [Game](../../lean/BackupGame.lean) defines a winning strategy by a well-founded tree of moves. A node either certifies capture in one cop move or supplies a cop move with winning continuations for every legal robber reply. Initial placement gives the cops the first turn with all labels present. [Doubling](../../lean/BackupDouble.lean) pairs the cops.
* [The board](../../lean/BackupBoard.lean) defines the actual vertices and edges. [The grid](../../lean/BackupGrid.lean) and [the two-string bound](../../lean/BackupLocal.lean) realize the required incidence conditions. [The graph lemmas](../../lean/BackupGraph.lean) give connectedness and triangle exclusion.
* [Opening](../../lean/BackupOpen.lean), [points](../../lean/BackupPoint.lean) and [lines](../../lean/BackupLine.lean) give the ordinary strategy. [Routes](../../lean/BackupRoutes.lean), [exits](../../lean/BackupExits.lean) and [evasion](../../lean/BackupEscape.lean) rule out all smaller attacking-game teams. [The one-cop case](../../lean/BackupOne.lean) uses the four-vertex path.

## Reproduction

From the repository root, run

```sh
cd lean
lake exe cache get
lake env python3 -B check.py BackupAnswer
```

The supplemental [checker](verify.py) solves both games on three small graphs, checks local incidences in the construction for $2\le k\le5$, and tests smaller grids where full graphs fit in memory. It does not enumerate the full graphs for $k\ge2$. Run `python3 -IB results/attacking-robber/verify.py` from the repository root.
