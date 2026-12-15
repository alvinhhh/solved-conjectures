# An exact finite window for additive integer masks

**🟡 Partial Lean · Unrefereed · 15 December 2026 UTC**

[Proof and construction](PROOF.md) · [Source, §VII](https://arxiv.org/pdf/2611.16066v3) · [Lean endpoint](../../lean/MaskAnswer.lean) · [Rational checks](verify.py)

Joonas Pääkkönen asks in *Optimal Additive Integer Masks for One-Guess Vulnerability under an Absolute-Moment Budget* (2026) how to design masks for nonuniform priors beyond a bit. A secret integer is sampled from a known distribution. An observer sees the sum of the secret and independent integer noise and gets one guess. The noise has a budget on its expected absolute value.

**For any finite prior**, the proof gives an exact algorithm for the minimum success probability $F(c)$ and an optimal mask at every budget $c$. A finite calculation determines the least cost $c_*$ at which the observer can do no better than always guessing a most likely secret. Below $c_*$, a finite linear program gives the whole frontier up to any chosen subcritical budget, including every optimizer there. The algorithm may be expensive.

For a nonconstant secret, put $P=\max_x p_x$.

* With one mode the critical cost is finite. For $\delta\downarrow0$, the excess at $c_*-\delta$ is of order $\delta/\log(1/\delta)$.
* With several modes the critical cost is infinite. If the extreme modes are $d$ apart, then $c(F(c)-P)\to Pd/4$.
* In either case there are infinitely many linear pieces, locally finite below the critical cost.

The key step is to turn a **value gap into a support bound**. Put exterior mass at zero and spend the saved moment on a small mixture with a better law. If the window is large enough, this strictly improves any mask with mass outside. The separate critical-budget calculation extends finitely many seed masses by maximum products along paths.

For example, for weights $(4,3,2)/9$ at $0,1,2$ and $B=1/16$, the relaxed window of radius one gives $L_1=265/288$. The uniform mask on $\{0,1\}$ costs $1/2$ and has value $13/18$. The difference exceeds $1/6$, so radius two already suffices through $B$. At $B$ the answer is $137/144$. The [checker](verify.py) verifies primal and dual certificates using exact fractions.

The source already gives the biased-bit and uniform-interval frontiers. The equality cases of its geometric decomposition also give a short answer on biased-bit uniqueness, recorded in §4 of the proof. We count the general finite-prior construction once. Searches through 15 December 2026 of the paper and related literature, preprints, research deposits, author materials and public repositories found no equivalent general construction. Coverage is incomplete.

## Formal scope

[MaskLaw](../../lean/MaskLaw.lean) uses real-valued laws on all of $\mathbb Z$, finite prior support, summable costs and the sum of pointwise maxima. [MaskWindow](../../lean/MaskWindow.lean) lifts a lower bound on a finite relaxation to arbitrary masks. [MaskAnswer](../../lean/MaskAnswer.lean) proves `IntegerMask.localization` and `IntegerMask.finite_frontier`. Given the lower certificate, a comparison law and the stated strict gap and size conditions, every mask outside the window admits strict improvement inside it. For all budgets through $B$ and every objective threshold, feasibility is equivalent with and without the support restriction.

The existence and computation of the certificates, the critical cost, polygonal structure, asymptotics and equality cases are proved in writing. The examples check four priors at five budgets each, the exceptional-step formula and four infinite masks with tied modes.

From the repository root with the [pinned setup](../../lean/README.md), run

```sh
python3 -IB results/integer-masks/verify.py
cd lean
lake exe cache get
lake env python3 -B check.py MaskAnswer
```
