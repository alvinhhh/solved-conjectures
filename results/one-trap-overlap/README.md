# Four regions improve the one-trap guarantee

**🟡 Partial Lean · Unrefereed · 29 December 2026 UTC**

[Catalogue](../../README.md) · [Proof](PROOF.md) · [Finite graph theorem](../../lean/TrapAnswer.lean) · [Algorithm](verify.py)

[Salim Rostami, §7, first question](https://arxiv.org/pdf/2612.38048v1#page=35) asks whether a polynomial-time algorithm can use overlapping regions to secure a larger fraction of the one-trap game value.

**Yes.** At most four connected regions suffice for a fraction of $125/134$, strictly greater than the sharp single-partition guarantee $8/(10-\sqrt2)$. Every point belongs to at most two regions. The construction works for length rewards, for arbitrary finite nonnegative Borel rewards in the paper's query model and for nonnegative vertex rewards on a finite connected graph.

The [proof](PROOF.md) first looks for a split that gives the desired guarantee. In the difficult case there are three large bundles. If one bundle can be split into two substantial pieces that both connect to the outside, the attacker uses four overlapping regions. Otherwise a single gate in each bundle blocks all sufficiently large attacks there. Randomizing the trap location over the gates, the attachment points and the reward measure certifies that the original split was already good enough.

The fraction is a worst-case guarantee. Its optimality and the separate two-trap question remain open here.

## What Lean proves

For any finite nonempty vertex type with a symmetric adjacency relation, connected by walks, and arbitrary nonnegative real vertex rewards, [`RootGame.four_regions`](../../lean/TrapAnswer.lean) gives the stated ratio against the supremum of all rival guarantees. [`RootGame.one_trap`](../../lean/TrapAnswer.lean) also constructs a probability distribution on trap locations bounding every rival. `RootGame.better_than_partition` proves the strict numerical comparison.

* [Strategies](../../lean/TrapSupport.lean) allow positive probability only on nonempty connected sets. Four slots, including any padding, have total incidence at most two at every vertex. A rival can use any finite number of slots, enough to represent every distribution on this finite set of regions.
* [Graph cuts](../../lean/TrapCore.lean) and [the sweep](../../lean/TrapRoad.lean) produce the three connections. [The rooted split](../../lean/TrapBundle.lean) and [the attack](../../lean/TrapAttack.lean) place the four regions. [The defense](../../lean/TrapFrame.lean) bounds every connected set. [The centroid argument](../../lean/TrapCenter.lean) includes the case of reward concentrated at a single vertex.
* The [written proof](PROOF.md) gives the algorithm, its running time, and the transfer to metric networks. The Lean result is an existence and payoff theorem for finite graphs. It does not formalize the implementation, computational complexity, or continuous network model.

## Reproduction

From the repository root, check the Lean files with

```sh
cd lean
lake exe cache get
lake env python3 -B check.py TrapAnswer
```

The [finite graph implementation](verify.py) uses exact rational arithmetic and Python 3.10 or newer with the standard library. Run `python3 -IB results/one-trap-overlap/verify.py` from the repository root for the self-tests. They include 35 examples across ten cases, 646 weighted graphs with binary weights on at most four vertices, 9,180 connected-region checks and 105 rescalings.

For a graph where the construction uses all four regions, run

```sh
python3 -IB results/one-trap-overlap/verify.py --exhaustive - <<'JSON'
{"weights":[0,0,0,"1/3","1/3","1/3",1,1],
 "edges":[[0,1],[1,2],[2,0],[0,3],[0,4],[0,5],[3,4],[4,5],[5,3],[1,6],[2,7]]}
JSON
```

The output includes the four attack probabilities, the defense and the guarantee $40/57$. The optional exhaustive check examines all 89 connected regions and finds a maximum payoff of $5/7$ against that defense. The two numbers bound the game value from below and above.
