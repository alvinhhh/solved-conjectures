# A counterexample for collecting triples on $3k+2$ coupons

[Catalogue](../../README.md) · [Schilling’s question, p. 73](https://publikationen.bibliothek.kit.edu/1000117773/64185860#page=81) · [Proof](PROOF.md) · [Prior results](SCOPE.md) · [Lean theorem](../../lean/ClusterMain.lean)

**✅ Fully Lean verified · Unrefereed · 29 December 2026 UTC**

If each draw gives three coupons, which distribution collects the full set in the fewest draws on average? On eight coupons, a distribution supported on just five triples beats every law proposed in Schilling’s Conjecture 6.2.3.

The same construction works for every $3k+2$ with $k\ge2$. The saving is **more than $9/280$ draws** even against the best choice of parameter and any relabeling. The five-coupon case follows positively from [Zderzhikov and Shabanov, Theorem 6.7](https://arxiv.org/html/2611.38970v1#S6).

## The replacement law

Draw triples independently from the same probability law until all coupons appear. Set aside two coupons as centers and split the other $3k$ into $k$ disjoint triples, called anchors. Schilling assigns the same probability $\alpha$ to each of the $3k$ triples formed by the centers and a third coupon. The remaining mass is divided equally among the anchors.

Keep the anchors, giving each mass $1/(k+1)$. Choose one of them and give each of its three coupons a triple with the two centers, of mass $1/[3(k+1)]$. Give all other triples mass zero. For eight coupons the five positive masses are $1/3,1/3,1/9,1/9,1/9$.

The difference comes from collecting an anchor without ever drawing it. All three of its coupons can arrive separately with the centers. Concentrating the mass makes this happen often enough to beat the entire proposed family, even after optimizing its parameter.

## The formal statement

In [the model](../../lean/ClusterEvents.lean), the coupon set is the disjoint union of two points and $k$ groups of three. A law is a real mass function on all subsets. `IsTripleLaw` requires nonnegative masses summing to one and supported on sets of size three. `Minimum` compares the mean to every such law. The recursion for the probability of still missing some coupon of $S$ after $n$ draws is
$$
 D_0(S)=\mathbf{1}_{S\ne\varnothing},\qquad
 D_{n+1}(S)=\sum_A p(A)D_n(S\setminus A).
$$
The mean is the sum of $D_n$ on the full set over all $n\ge0$, in the extended nonnegative reals. Thus the comparison includes laws with infinite mean.

[Finite differences](../../lean/ClusterKernel.lean) evaluate sums of probabilities of avoiding one set of labels while seeing every one of several disjoint groups. The [lower bound](../../lean/ClusterBound.lean) and the [saving from concentration](../../lean/ClusterBonus.lean) yield the following theorems in [ClusterMain](../../lean/ClusterMain.lean).

* `Cluster.competitor_valid` verifies the constructed law. `Cluster.competitor_anchor` and `Cluster.competitor_spoke` give its exact masses.
* `Cluster.strict_gap` proves the strict additive gap for every allowed parameter and every permutation of the coupons.
* `Cluster.no_proposed_minimizer` rules out any proposed law as a global minimizer. `Cluster.schilling_623_false` rules out even the existence of a parameter whose orbit describes all minimizers.

The result concerns mean collection time. It does not identify the true optimum or assert superiority at every draw count. The separate conjecture on $3k+4$ coupons is [Vermutung 6.2.2](https://publikationen.bibliothek.kit.edu/1000117773/64185860#page=81).

## Reproducing the comparison

From the repository root run

```sh
(cd lean && lake env python3 -B check.py ClusterMain)
python3 -IB results/schilling-star/verify.py
```

Lean proves the result for all $k\ge 2$. The [independent calculation](verify.py) checks the first case by two methods. It conditions on the next draw and also sums over the 255 nonempty subsets of the eight coupons. The proposed family's mean is a rational function of its total spoke mass. A polynomial sign check gives the strict comparison
$$
\frac{1503}{280}<\frac{27}{5}<\mathbb E T_{\mathrm{proposed}}.
$$
The Python check uses only the standard library and also runs with `-IBO`. Add `--bad` to see it reject a false lower bound.
