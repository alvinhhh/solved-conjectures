# When uniform approximation reverses convex order

[Catalogue](../../README.md) · [Proof](PROOF.md) · [Lean source](../../lean/XuReversal.lean) · [Exact checks](verify.py)

**✅ Fully Lean verified · Finite reversals · Unrefereed · 25 December 2026 UTC**

[Chuang Xu and Arno Berger, Remark 5.13, p. 22](https://www.math.ualberta.ca/~aberger/papers/constrained_jat.pdf#page=22) conjectured that best uniform $r$-approximations preserve convex order for every $r>1$. Here “uniform” assigns the same mass $1/n$ to each of $n$ chosen points, with repetitions allowed. Distance is the $L^r$ norm of the difference of quantile functions. Write $A_{n,r}$ for the optimal approximation.

**Only $r=2$ works.** For every $n\ge2$ and $r>1$ with $r\ne2$, there are symmetric empirical laws $\mu\le_{\rm cx}\nu$ for which the approximations go strictly the other way. In particular their means still agree.

At $n=2$, take $\nu$ uniform on the six entries $(-1,-b,0,0,b,1)$ and $\mu$ supported equally at $\pm(1+b)/3$. Choose $b=0$ below $r=2$ and $b=1$ above it. Each half of the quantile list for $\nu$ has its best centre strictly closer to zero than its mean. Inserting $3(n-2)$ zeros into both lists gives the general example.

The [written proof](PROOF.md) also gives a pair of symmetric bounded densities for each $n\ge2$ that works simultaneously for all $r>1$ except 2. Another fixed pair of bounded densities makes the output means different for every $n\ge1$ and every such $r$. These strengthenings use different examples.

## Sources and scope

* [Xu and Berger, Journal of Approximation Theory 244 (2019), 1–36](https://doi.org/10.1016/j.jat.2019.03.005) give the quantile distance in (2.2), the optimization in Theorem 5.5 and the conjecture in Remark 5.13. It also appears in [arXiv v3, p. 23](https://arxiv.org/pdf/1704.07871v3#page=23) and [Xu's thesis, Remark 2.37](https://ualberta.scholaris.ca/server/api/core/bitstreams/13ed0154-c959-4fe9-9e83-dcb48c198ab4/content).
* [D. M. Baker (2015)](https://www.sciencedirect.com/science/article/pii/S0167715215003211) is credited for the quadratic result by Xu and Berger. A proof is included here. The optimization over unrestricted weights is a different question.
* The [formal proof](../../lean/XuReversal.lean) works directly with sorted quantile lists. Its target `XuBerger.reversal` compares all convex test functions and all ordered real competitors for each target size $n\ge2$ and every real $r>1$ other than 2. `XuBerger.best_unique` proves uniqueness of the optimizing sorted tuple. The correspondence with the paper's integral formula is explained in the [proof](PROOF.md#quantile-blocks). The continuous examples, size one and the positive quadratic case have written proofs.
* The searches for earlier resolutions were limited. No historical priority is claimed.

See the [Lean instructions](../../lean/README.md). Run the formal proof and the supplementary exact arithmetic checks from the repository root.

~~~sh
(cd lean && lake env python3 -B check.py XuReversal)
python3 -IB results/uniform-convex-order/verify.py
~~~
