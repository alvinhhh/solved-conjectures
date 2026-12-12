# Normalized Banzhaf power can depart from nearly equal weights

[Catalogue](../../README.md) · [Proof](PROOF.md) · [Lean theorem](../../lean/KurzBound.lean)

**✅ Fully Lean verified · Unrefereed · 11 December 2026**

**Answer.** No dimension-independent constant $C$ bounds the one-norm error of the normalized Penrose–Banzhaf index by $C\Delta\Lambda$ at quota $1/2$. Here $\Delta$ is the largest normalized weight and $\Lambda$ is the ratio between largest and smallest positive weights. This answers [Sascha Kurz, Conjecture 1, p. 4](https://arxiv.org/pdf/1808.03197v2#page=4).

The number of voters is allowed to grow. The result is consistent with bounds whose constants depend on that number.

For odd $m$, give $m$ voters weight $2m+1$ each and $m$ voters weight $2m-1$ each. Set the quota to half the total. Only coalitions with exactly $m$ voters need their weights compared. Exchanging a high voter and a low voter in one of these coalitions changes the outcome precisely when the other members are evenly split between the two classes.

This produces an error of order $1/\sqrt{m}$ while $\Delta$ is of order $1/m$ and $\Lambda$ tends to one. The proof uses elementary binomial bounds. It rules out the proposed rate and remains consistent with convergence of the error to zero.

## Source and prior work

The conjecture appears in both the [original preprint](https://arxiv.org/pdf/1808.03197v1#page=4) and the [July 2026 revision](https://arxiv.org/pdf/1808.03197v2#page=4) of *A note on limit results for the Penrose–Banzhaf index*, [Theory and Decision 88 (2020), 191–203](https://doi.org/10.1007/s11238-019-09726-3). The number and formula here follow the public preprints. Access to the journal text was limited.

The same examples give identical normalized Penrose–Banzhaf and Shapley–Shubik vectors. [Kurz, Corollary 5.7, December 7, 2026](https://arxiv.org/pdf/1808.03165v3#page=15) already disproves the unrestricted linear Shapley–Shubik estimate. That result uses a family whose weight ratio grows. Here the weight ratio tends to one, which keeps the extra factor in Conjecture 1 bounded.

Searches on December 11, 2026 (Pacific time) covered both preprints, the author's publications, citing works, indexed papers, DataCite records, public proof archives including the [reference catalogue](https://github.com/1337isnot1337/solved-conjectures/tree/080f6dbb8651f7b48dcdc600b2a7ac0d657a94d5), and related voting-power bounds. No earlier resolution of Conjecture 1 surfaced. Some citation and full-text searches were incomplete. Priority remains unconfirmed.

## Reproduction

The [formal conclusion](../../lean/KurzBound.lean) constructs arbitrarily large electorates for every real $C>0$. The voter type is the disjoint union of two labelled sets of size $m$. Numbering them consecutively gives the usual $2m$-coordinate vector. The two exhibited labels attain the maximum and minimum weight. The [definitions](../../lean/KurzReal.lean) count all labelled swings at normalized quota $1/2$ and divide by their positive total. The formal proof establishes a sufficient lower bound on the distance. The exact absolute-value formula and the asymptotic interpretation in the text are additional observations.

The ten local modules use Lean 4.35.0 and passed a clean build and kernel replay with 26 audited declarations. Dependencies are limited to the standard axioms of propositional extensionality, classical choice and quotient soundness. From the repository root, with [pinned dependencies](../../lean/README.md) installed, run

    (cd lean && lake env python3 -B check.py KurzBound)
    python3 -B results/banzhaf-span/verify.py

The [independent integer checker](verify.py) tests swing counts for 55 class sizes, up to 1,001 voters per class. It also enumerates all 17,476 labelled coalitions across the games with $m=1,3,5,7$. The proof of the full family uses no finite search.

AI systems developed and formalized the counterexample and independently checked its reasoning and scope.
