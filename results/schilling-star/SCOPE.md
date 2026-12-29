# Scope and prior results for the concentrated-spoke construction

The claim on [Schilling’s printed p. 73](https://publikationen.bibliothek.kit.edu/1000117773/64185860#page=81) is a statement about the **entire minimizing family**. Each independent draw is a three-element subset. For $n=3k+2$ the proposed law gives all $3k$ triples through a fixed pair the same probability $\alpha$ and gives each of the $k$ disjoint peripheral triples probability $(1-3k\alpha)/k$. This is Vermutung 6.2.3. The same subsection includes Vermutung 6.2.2, on $3k+4$ coupons.

The [comparison proof](PROOF.md) covers every integer $k\ge2$. The construction rules out every parameter value. It does not optimize among the remaining laws.

**The five-coupon case is already known.** Theorem 6.7 in [Zderzhikov and Shabanov, arXiv:2611.38970v1, §6](https://arxiv.org/html/2611.38970v1#S6) characterizes the minimizing distributions when a draw omits two coupons. At $a=5$, take $m=1$. Complementing the isolated edge gives the peripheral anchor, while complementing each triangle edge gives one of the proposed spokes. The triangle has total mass $\theta$, so $\alpha=\theta/3$ and $\beta=1-\theta$. Their uniqueness statement proves exactly the $k=1$ case. Thus the conjecture holds there by prior work and fails in all the larger cases. The seven-coupon discussion in §8 concerns a different residue class and, for missing triples, a different draw size.

Other close comparisons include [Berend and Sher on the uniform group law](https://arxiv.org/html/2509.17201v2) and [Long on optimal packages and improvements over uniform sampling](https://hexagonmath.org/2611.00814v2). Improving on the uniform law over all triples does not exclude Schilling’s much smaller structured family. The [seven-point missing-triple example in TrureTuring](https://the-omega-institute.github.io/trureturing-mdbook/Blueprint/D5/S3/Combinatorics/Probability/CouponMissingTripleCounterexample.html) concerns simultaneous comparison of deadlines for draws of size four.

In targeted checks through 29 December 2026 UTC, no earlier exclusion of all the proposed laws at $k\ge2$ was identified. These checks cannot certify priority.
