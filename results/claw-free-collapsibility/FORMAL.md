# Formal proof of the claw-free bound

The Lean modules in [lean](../../lean/) use Mathlib with Lean 4.35.0. They cover the general degree-sum upper bound and the exact extremum for every even degree cap.

In [ClawFamily](../../lean/ClawFamily.lean) a face is a finite set. A free face has a greatest coface. The inductive predicate `Collapses d K` removes all cofaces of one such face of size at most $d$ per step, down to the void family. In [ClawGraph](../../lean/ClawGraph.lean) a graph is a symmetric loopless neighborhood system. Its complex at $n$ consists of the sets containing no independent set of size $n$.

[ClawBound](../../lean/ClawBound.lean) proves the following theorems in the namespace `ClawStars`.

* `degree_sum_bound` allows any budget bounding $|A|+\lfloor\sum_{a\in A}\deg(a)/2\rfloor$ on independent sets of size below $n$.
* `claw_free_bound` gives $(n-1)+\lfloor (n-1)\Delta/2\rfloor$ for maximum degree at most $\Delta$.
* `claw_free_even` gives $(s+1)(n-1)$ for maximum degree at most $2s$.

[ClawSharp](../../lean/ClawSharp.lean) proves `ClawStars.Cycle.sharp`. For every $m,s\ge0$, the graph defined in [ClawCycle](../../lean/ClawCycle.lean) is claw-free, has maximum degree at most $2s$, and admits a collapse at threshold $n=m+1$ with budget $d$ if and only if $d\ge(s+1)m$. This is sharpness under a degree cap. No regularity assertion is needed, including at $m=0$. The odd-degree examples are outside these eleven modules.

After [installing the pinned dependencies](../../lean/README.md), run the following from the repository root.

```sh
cd lean
lake env python3 -B check.py ClawSharp
```

This checks the eleven modules, audits the axioms of all 121 registered declarations and replays their proofs. The only permitted axioms are `propext`, `Classical.choice` and `Quot.sound`.
