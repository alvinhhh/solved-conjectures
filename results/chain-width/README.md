# Width of configurations of chains

[Catalogue](../../README.md) · [Proof](PROOF.md) · [Binary-tree argument](RANK.md) · [Lean statements](../../lean/ChainSweep.lean) · [Exact checks](verify.py)

**🟡 Partial Lean · Unrefereed · 26 December 2026 UTC**

Cao, Qi and Wang ask in [Question 11.2](https://arxiv.org/pdf/2611.34013v1#page=62) whether the width of configurations of $k$ chains is polynomially bounded in $k$. The answer is **yes**. In their [Definition 5.4](https://arxiv.org/pdf/2611.34013v1#page=30), width measures how many processed vertices still have outstanding demands at the worst prefix of a best processing order.

Let $W(k)$ be the supremum over all such configurations and put $L=\lceil\log_2(2k)\rceil$. The [upper bound](PROOF.md) for $k\ge2$ is

$$
W(k)\le4k+2\,000\,000 k^2 L^2.
$$

For all sufficiently large $k$, $W(k)\ge k\log_2(k)/16384$. A linear width bound is therefore impossible. The precise order remains open. The separate quadratic example in §7 concerns the cost of spherical cuts, even in a sortable configuration.

Question 11.1 concerns running time. See the separate algorithms of [Amiri](https://arxiv.org/abs/2611.36595) and [Lochet, Ramanujan and Saurabh](https://arxiv.org/abs/2611.36548). The lower bound here concerns Definition 5.4 alone. No priority claim is made.

## Verification

The [second argument](RANK.md) proves an $O(k^7)$ bound. For the encoded configurations with $k\ge2$, `ChainSweep.Config.rank_bound` proves $r(X)\le k^2+\binom{k}{2}$ without external width hypotheses. `ChainSweep.Config.polynomial_width` proves the polynomial width estimate **conditional on four inputs** from CQW Lemmas 6.6, 8.8, 9.4 and 9.5. The [formal correspondence](RANK.md#correspondence-to-the-formal-proof) explains these inputs and the witness choice. The near-quadratic upper bound and the lower bounds are written proofs.

Run `python3 -IB verify.py` or `python3 -IBO verify.py`. The standard-library program checks configurations built from all 1,099 labelled simple graphs on one through five vertices, compares exact width computations on small covers, checks selectors against cycle enumeration and tests ties and invalid covers. These finite checks illustrate the definitions.
