# The exact stability threshold for two ordered preference domains

[Catalogue](../../README.md) · [Proof](PROOF.md) · [Lean theorems](../../lean/StableThreshold.lean) · [Exact checks](verify.py)

**✅ Fully Lean verified · Exact finite criterion in integer quotas · Unrefereed · 25 December 2026 UTC**

[Scriven and Kohli, second direction on page 25](https://arxiv.org/pdf/2611.02325v2#page=25) ask for a characterization of stability on restricted domains such as single-peaked preferences. For a committee of size $k$, which pairs $(p,r)$ guarantee a stable committee in **every** election in the domain?

On single-peaked profiles, on single-crossing profiles and on their intersection, the answer is the same.

$$
\boxed{\lceil kr\rceil\lfloor1/p\rfloor\le k}
$$

More precisely, for $n$ voters and $m>k$ candidates set $a=\lceil np\rceil$ and $b=\lceil kr\rceil$. The exact finite criterion is $b\lfloor n/a\rfloor\le k$. If $m=k$, elect everyone.

For example, at $(1/2,1/2)$ every election in either domain admits a stable committee when $k$ is even. If $k$ is odd, an odd electorate still gives a guarantee. With an even electorate and $m>k$ some profiles have no stable committee.

The construction chooses a small set of winners, removes them, then repeats on the remaining candidates. Each round gives every qualifying group another distinct defender against each candidate left outside. The proof uses the uniform committees of [Aziz et al., Propositions 5 and 7](https://arxiv.org/pdf/1701.08023#page=11) and the obstruction behind Scriven and Kohli’s [Theorem 1](https://arxiv.org/pdf/2611.02325v2#page=8) and [Corollary 6](https://arxiv.org/pdf/2611.02325v2#page=13).

The threshold is for universal existence. Particular elections can have stable committees outside this region. The unrestricted decision problem near $(1/2,1/2)$ is separate.

A targeted search found no previous general sufficiency result for these two domains. The one-round argument and the unrestricted obstruction are due to the works cited above.

## Verification

From the repository root, [use the pinned Lean project](../../lean/README.md) and run

```sh
(cd lean && lake env python3 -B check.py StableThreshold)
python3 -IB results/stability-threshold/verify.py
```

`StableThreshold.peaked_threshold`, `crossing_threshold` and `joint_threshold` prove the equivalences at every finite electorate size in integer quota form. The [proof](PROOF.md) gives the elementary rounding steps relating these quotas to real $p,r$ and the formula over all electorate sizes. The optional checker enumerates small strict profiles, checks the quantified condition directly, and tries every committee on the obstruction profiles.
