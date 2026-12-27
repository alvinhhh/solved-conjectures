# Maximum matching suggestions with capacities two and three

[Combined proof](PROOF.md) · [Three suggestions per vertex](THREE.md) · [Sharp result for two](TWO.md) · [Exact inequalities](verify.py) · [Lean lemmas](../../lean/SuggestedMatching.lean)

**🟢 Partial Lean with computer-assisted proof · Unrefereed · 27 December 2026 UTC**

Does replacing the suggested matching by a maximum $b$-matching improve the competitive ratio? Yilong Feng, Haolong Li and Xiaowei Wu suggest this substitution in [*Online Matching with KIID Edge Arrivals*, §5, printed pp. 19–20](https://arxiv.org/pdf/2606.16537v1#page=20). For the direct greedy rule the answer depends on $b$ and on how ties are broken.

* **Three suffices.** Among maximum-cardinality 3-matchings choose one minimizing the sum of squared degrees. Greedy restricted to that suggestion achieves at least **0.636** on every finite horizon. This exceeds the paper's [general guarantee of 0.6342](https://arxiv.org/pdf/2606.16537v1#page=12). An arbitrary maximizer can give less than 0.603.
* **Two falls short.** The optimal worst-case guarantee using a single fixed maximum 2-matching is exactly $2(1-e^{-3})/3=0.63347528775475\ldots$. This beats the [ordinary suggested matching value](https://arxiv.org/pdf/2606.16537v1#page=11) $1-1/e$ but falls below 0.6342. A family with a unique maximizer gives the upper bound.

These are comparisons to proved guarantees. The true worst-case ratio of the paper's two-phase policy may be higher. The bound for three does not reach the 0.6383 special guarantee for graphs with perfect matchings. A [later algorithm by the same authors](https://arxiv.org/pdf/2612.40856v1#page=13) already achieves 0.6928 for the broader, edge-weighted problem. The question here concerns the specific maximum-cardinality substitution.

## Model and tie rules

A known finite loopless multigraph has $m\ge1$ labeled edge types. Parallel labels are distinct. Draw $m$ times independently and uniformly with replacement. In the [integral-rate formulation](https://arxiv.org/pdf/2606.16537v1#page=8), replace a type of rate $r$ by $r$ unit labels, marking each occurrence independently and uniformly with one of its labels. This gives the required law, with no change in feasible ordinary matchings on a realization.

Before any draws choose a subset $H$ of the labels of largest possible size subject to degrees at most $b$. Each label is available once in this optimization. A draw is accepted irrevocably if and only if its label belongs to $H$ and both endpoints are free. Thus the output still has degree at most one. Compare its expected cardinality with the expected maximum cardinality of an ordinary matching on the realized labels. The ratio is the quotient of these expectations.

The source question leaves tie-breaking and conflict handling open. For three we give a polynomial-time selection rule in the expanded graph. For two we allow arbitrary preprocessing and optimize the choice among maximizers. The upper bound for two allows randomized preselection and even discretionary rejections after preselection. Changing the suggestion in response to arrivals or accepting outside it is beyond that upper bound.

## Relation to earlier work

Feng, Li and Wu's [December paper, §3](https://arxiv.org/pdf/2612.40856v1#page=6) already analyzes *Two-Suggested Matching*. Its warm-up uses the union of ordinary matchings from two simulated supports. That union can include at most two labels on a triangle. A maximum 2-matching of the triangle includes all three. Their Lemma 3.2 supplies the Poisson comparison, and the proof of Theorem 3.3 contains the local probability $g=(1-e^{-3})/3$ and the value $2g$ in a conditional bound. The [later odd-cycle calculation](https://arxiv.org/pdf/2612.40856v1#page=13) also uses $g$. The unrestricted 0.6928 guarantee uses a mixture involving a fractional-matching solution.

Our sharp value for two comes from comparing the deficiency of the realized optimum with the selected components and from forcing a unique maximum 2-matching. The argument for three uses alternating walks, the tie rule and disjoint events in which an earlier acceptance blocks a rival. Earlier degree-two preprocessing for [vertex arrivals](https://arxiv.org/pdf/0905.4100#page=7) has a different arrival and routing model. Targeted searches on 27 December 2026 for the paper identifiers, authors, maximum $b$-matching suggestions and KIID edge arrivals found no matching sharp theorem for two or corresponding 0.636 guarantee for three. The second paper is very recent, and priority remains unconfirmed.

## Verification

[SuggestedMatching.lean](../../lean/SuggestedMatching.lean) proves that an optimal balanced 3-matching exists and that the two alternating reachability classes have the required degrees. It defines greedy play on a finite draw history and proves that different credits are charged to different accepted labels. The subnamespace `Force` proves uniqueness of the maximum 2-matching on the triangle chain and the resulting bound by the number of triangles with an internal arrival. The lemmas `two_bound` and `three_bound` combine the stated inequalities for the two degrees.

The probabilistic estimates, enumeration of local configurations, offline bounds, component exchanges for degree two, polynomial-time construction and limiting calculations are in the written proofs. [The checker](verify.py) uses integer and rational arithmetic for the local inequalities for three, the exceptional components, both tie examples and the scalar estimates for two. It does not simulate large random instances.

Use the [pinned Lean setup](../../lean/README.md) and run from the repository root.

```sh
(cd lean && lake env python3 -B check.py SuggestedMatching)
python3 -IB results/suggested-matching/verify.py
python3 -IBO results/suggested-matching/verify.py
```
