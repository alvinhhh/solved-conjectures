# Proofs and counterexamples

Each original entry counts once, whether it addresses a named conjecture, an open question or a broader research direction. All results are unrefereed.

Each entry links to the source, the complete argument, the closest prior work located and instructions for reproducing its checks.

<!-- catalogue-counter:start -->
| Original entries | Verification | Excluded | Repository-wide Lean audit |
| :---: | :---: | :---: | :---: |
| **62** | 57 ✅ · 0 🟢 · 5 🟡 · 0 ⬜ | 3 ([corrections](#corrections)) | 695 [modules](lean/README.md) · 3976 [declarations](lean/proofs.json) |
<!-- catalogue-counter:end -->

## Catalogue

| Problem | Answer | Verification | Proof |
| --- | --- | :---: | --- |
| [Wang’s balanced spider threshold](results/wang-spider-threshold/) | For every $p\ge5$, the last tie occurs at $p\lfloor(p-2)^2/4\rfloor+2$. | [✅](lean/SpiderWang.lean) | [Proof](results/wang-spider-threshold/PROOF.md) |
| [Foster–Saarela–Vanhatalo on mapped exponents](results/mapped-critical-exponent/) | The exact supremum is $F(n)=2n-2$ for every $n\ge2$. | [✅](lean/WordAnswer.lean) | [Proof](results/mapped-critical-exponent/PROOF.md) |
| [Optimal binary linear sketches](results/binary-linear-sketches/) | For every $n>k$, the exact region where truncation is best is already determined at $n=k+1$. This also gives a finite criterion for existence of a best sketch. | [✅](lean/RegionAnswer.lean) | [Proof](results/binary-linear-sketches/PROOF.md) |
| [Lee–O’Neill–Van Over on restoring generators](results/restoring-generators/) | No. Restoring 34 removes the length set $\{4\}$ from an otherwise unchanged system. | [✅](lean/Omissions.lean) | [Proof](results/restoring-generators/PROOF.md) |
| [Dailly, Moncel and Parreau on path periods](results/attachment-periods/) | A growing arm can double the least period from 8 to 16. For moves of sizes $1,\ldots,N$ the [least period is always $N+1$](results/attachment-periods/INTERVAL.md), with an explicit bound on the preperiod. | [✅](lean/Periods.lean) | [Proof](results/attachment-periods/PROOF.md) |
| [Chandak–Goel–Peters on completing equal shares](results/temporal-mes/) | No. Every completion of a forced seven-round prefix violates even JR. | [✅](lean/MES.lean) | [Proof](results/temporal-mes/PROOF.md) |
| [Dailly’s fixed-size subtraction on trees](results/fixed-size-trees/) | Yes for every positive move size. All maximal plays have the same length. | [✅](lean/FixedTree.lean) | [Proof](results/fixed-size-trees/PROOF.md) |
| [Neighborhood grids · Conjecture 5.11](results/neighborhood-grid-uniqueness/) | The proposed three-column grid has a unique stable placement at every height. | [✅](lean/GridUnique.lean) | [Proof](results/neighborhood-grid-uniqueness/PROOF.md) |
| [Neighborhood grids · Conjecture 6.15](results/neighborhood-grid-maximizers/) | Exactly $2F_{wh+1}$ normalized point sets maximize the stable-state count for $w,h>1$ and $wh>4$. | [✅](lean/GridCount.lean) | [Proof](results/neighborhood-grid-maximizers/PROOF.md) |
| [Britten–Kinyon–Kunen–Phillips · Problem 7.5](results/universal-flexibility/) | Yes. A commutative universally flexible loop of order 1,024 satisfies AAIP and fails the middle Bol identity. | [✅](lean/AllIsotopes.lean) | [Proof](results/universal-flexibility/PROOF.md) |
| [Goel–Jiang–Zhou on the fractional Nash core](results/fractional-nash-core/) | Every voter’s unweighted utility is identical across all solutions, even with different weights. | [✅](lean/Nash.lean) | [Proof](results/fractional-nash-core/PROOF.md) |
| [Liggett on positive cubic factors](results/liggett-p3/) | No. A positive sextic satisfies every $\sqrt{2}$ inequality strictly but has no such factorization. | [✅](lean/LiggettSix.lean) | [Proof](results/liggett-p3/PROOF.md) |
| [Kroer–Peters on public goods with funding caps](results/capped-utilities/) | Every optimum of Program (16) gives the same individual utilities for fixed normalized values. | [✅](lean/CappedUtilities.lean) | [Proof](results/capped-utilities/PROOF.md) |
| [Britten–Kinyon–Kunen–Phillips, Problem 7.3](results/middle-automorphisms/) | A loop of order 256 fails the antiautomorphic inverse property even though every middle inner mapping in every loop isotope is an automorphism. | [✅](lean/Universal.lean) | [Proof](results/middle-automorphisms/PROOF.md) |
| [Cazenave on Laplacian energy, N2b](results/laplacian-energy/) | A connected graph on 40 vertices has energy at most 64, below the proposed lower bound of 66. | [✅](lean/EnergyAnswer.lean) | [Proof](results/laplacian-energy/PROOF.md) |
| [Rupnik Poklukar on maximizing tree diameters](results/inverse-diameters/) | For exact maximum degree $\Delta\ge4$, at most nine final scores determine all maximizing diameters, including ties. | [✅](lean/InverseSelection.lean) | [Proof](results/inverse-diameters/PROOF.md) |
| [Brower et al. on the frequency of tasty and bland gluings](results/gluing-frequencies/) | The limiting proportions for ordered presentations follow from the maximum gaps, blandness and extreme generators of the two factors. | [✅](lean/GlueGeneral.lean) | [Proof](results/gluing-frequencies/PROOF.md) |
| [Johnson–Steinerberger on optimal transport](results/transport-degree/) | Under the rectangle cost condition, the largest source degree is $\lceil n/m\rceil+m-2$ for $2\le m\le n$. A [piecewise bound for mean degrees](results/transport-degree/AVERAGES.md) is asymptotically sharp uniformly in $n\ge m$. | [✅](lean/AverageUniform.lean) | [Proof](results/transport-degree/PROOF.md) |
| [Kroer–Peters on first-order methods for capped public goods](results/capped-dynamics/) · *Research direction* | Explicit updates keep the reported allocation feasible and converge in both funding and personalized prices to a Lindahl equilibrium. | [✅](lean/CappedDynamics.lean) | [Proof](results/capped-dynamics/PROOF.md) |
| [Liu on the cubes of triangle medians](results/liu-medians/) | The sharp inequality is strict for acute triangles. Among nonobtuse triangles, equality holds exactly for right isosceles triangles. | [✅](lean/LiuTriangle.lean) | [Proof](results/liu-medians/PROOF.md) |
| [McNew–Setty on the covering function](results/covering-product/) | For positive coprime integers, $c(mn)\le c(m)c(n)$, with equality exactly when a factor is one. | [✅](lean/CoverProduct.lean) | [Proof](results/covering-product/PROOF.md) |
| [Knapp on the Tutte convolution of interval greedoids](results/knapp-convolution/) | The convolution identity forces a matroid. Equality as polynomials in $x$ at $y=1$ already suffices. | [✅](lean/KnappAnswer.lean) | [Proof](results/knapp-convolution/PROOF.md) |
| [Johnson–Ravi on mixed additive triples](results/ternary-triples/) | The proposed construction maximizes the number of ordered triples $a+b=b'$ for every pair of set sizes in $\mathbb F_3^n$. | [✅](lean/JohnsonRavi.lean) | [Proof](results/ternary-triples/PROOF.md) |
| [Kroer–Peters on caps for groups of public goods](results/group-caps/) | For any fixed population of at least two, the original price rules guarantee equilibrium for every positive budget split and supported valuation profile exactly when the individual limits and total budget imply all group caps. | [✅](lean/GroupCaps.lean) | [Proof](results/group-caps/PROOF.md) |
| [Dailly on global reduction of subdivided stars](results/star-reduction/) | For connected subtraction with moves of sizes $1$ through $N$, reducing every arm modulo $N+1$ preserves the Grundy number for all stars exactly when $1\le N\le5$. | [✅](lean/StarReduction.lean) | [Proof](results/star-reduction/PROOF.md) |
| [Prunescu–Shunia, Open Problem 11](results/recurrence-mod-div/) | Two quotient digits give an arithmetic proof of the remainder-first formula for recurrence terms. A common factor removes the correction for every $n\ge1$. | [✅](lean/ModDivOffset.lean) | [Proof](results/recurrence-mod-div/PROOF.md) |
| [Gafni–Lavi–Tennenholtz on Deegan–Packel power](results/deegan-packel-ratio/) | The sharp ratio of aggregate power to weight share is $2$. The upper bound holds for every quota. | [✅](lean/PackelReal.lean) | [Proof](results/deegan-packel-ratio/PROOF.md) |
| [Gafni–Lavi–Tennenholtz, Conjecture 6.1](results/weighted-voting-splits/) | Every simultaneous split preserves at least half the aggregate Shapley–Shubik power of the splitting voters. The factor is sharp. | [✅](lean/PivotUniform.lean) | [Proof](results/weighted-voting-splits/PROOF.md) |
| [Aguech et al., Remark 2 on step-reinforced walks](results/reinforced-walk/) | At $\alpha=1$ and every exponent $a<1$ sufficiently close to $1$, a suitable symmetric innovation law of finite positive variance gives a standard normal limit. | [✅](lean/ElephantFinal.lean) | [Proof](results/reinforced-walk/PROOF.md) |
| [Kroer–Peters on merging segments of a public good](results/splc-layers/) | Even the unique optimal payments for the segments can give a core allocation that no personalized prices on the original goods support. | [✅](lean/SplcLayers.lean) | [Proof](results/splc-layers/PROOF.md) |
| [Chu–Vasseur, Problem 7 on Schreier counts](results/schreier-shifts/) | For every positive rational parameter, either count determines the other by a finite sum of fixed shifts. The unshifted display as printed is impossible. | [✅](lean/SchreierAnswer.lean) | [Proof](results/schreier-shifts/PROOF.md) |
| [Cyrusian, Domat, Ren and Ward, Conjecture 2](results/betti-catenary/) | The two $p$-catenary degrees of $18$ in $\langle4,6,7,9\rangle$ differ for every parameter except $p=1$. The element is Betti. | [✅](lean/BettiAnswer.lean) | [Proof](results/betti-catenary/PROOF.md) |
| [Gafni, Lavi and Tennenholtz, unequal small voters](results/unequal-small-voters/) | If small weights lie in $[s,2s)$ and big weights are at least $2s$, the big voters have at most twice their weight share in Shapley–Shubik power. This is sharp for every real $s>0$. | [✅](lean/ScaleReal.lean) | [Proof](results/unequal-small-voters/PROOF.md) |
| [Kurz, Conjecture 1 on Penrose–Banzhaf power](results/banzhaf-span/) | At half quota the ratio of the error to $\Delta\Lambda$ is unbounded, even when the largest and smallest weights have ratio tending to one. | [✅](lean/KurzBound.lean) | [Proof](results/banzhaf-span/PROOF.md) |
| [Cyrusian, Domat, Ren and Ward, Conjecture 5](results/recurring-infinity-gaps/) | For a compound sequence, the gaps between successive maximum multiplicities that occur at infinitely many elements are exactly $1,\ldots,b_1$. | [✅](lean/NormAnswer.lean) | [Proof](results/recurring-infinity-gaps/PROOF.md) |
| [Krotov, Problem 2 on affine factorizations](results/affine-lines/) | Yes in $\mathbb Q^3$. For infinite affine spaces over a field with more than two elements, existence is equivalent to dimension at least three. Finite existence remains separate. | [✅](lean/AffineClassification.lean) | [Proof](results/affine-lines/PROOF.md) |
| [Kroer–Peters on nonlinear preferences under funding caps](results/capped-ces/) · *Research direction* | One convex minimization gives a Lindahl equilibrium for mixed CES preferences, including linear, Cobb–Douglas and fixed-proportions participants in the same market. | [✅](lean/CappedCES.lean) | [Proof](results/capped-ces/PROOF.md) |
| [Cyrusian, Domat, Ren and Ward, Conjecture 1](results/last-support-gap/) | No. A gap of three between consecutive support sizes occurs for the last time at $2541$, where the support sizes are $1,5,8$ and the largest gap is four. | [✅](lean/LastAnswer.lean) | [Proof](results/last-support-gap/PROOF.md) |
| [Bednay and Bozóki, dice for Paley tournaments](results/paley-dice/) | For every prime $p>3$ with $p\equiv3\pmod8$, a single construction realizes the tournament with $(p-1)/2$ faces per die. At three, one face cannot realize the cycle. | [✅](lean/PaleyMain.lean) | [Proof](results/paley-dice/PROOF.md) |
| [Glen and Simpson, normalized total run length](results/total-run-length/) | The sum of the lengths of all runs in a nonempty word of length $n$ is at most $n^2/2$. Only a pair of identical letters attains equality. | [✅](lean/RunAnswer.lean) | [Proof](results/total-run-length/PROOF.md) |
| [Cyrusian, Domat, Ren and Ward, Conjecture 4](results/compound-infinity-interval/) | For any compound sequence, all gaps between successive maximum multiplicities form an initial interval $1,\ldots,D$, including gaps seen only finitely often. | [✅](lean/IntervalAll.lean) | [Proof](results/compound-infinity-interval/PROOF.md) |
| [Sharp test for power counts in permutation packings](results/power-cutoff/) | At overlap $m>0$, testing against the base $N(2)$ first suffices at $\max(3,\lceil m/3\rceil)$ copies, except that $8,9$ need four and $12$ needs five. | [✅](lean/Cutoff.lean) | [Proof](results/power-cutoff/PROOF.md) |
| [Reznick’s planar mediated-set dichotomy](results/planar-mediated-sets/) | For an even lattice triangle, the greatest mediated set is either the vertices and edge midpoints or every lattice point in the triangle. | [✅](lean/MedGreatest.lean) | [Proof](results/planar-mediated-sets/PROOF.md) |
| [How closely does Shapley–Shubik power track voting weight?](results/shapley-rate/) | For quota $q$ and weight cap $\delta$, the worst-case total absolute error is of order $\min(1,\sqrt{\delta/\min(q,1-q)})$ under either tie rule. | [✅](lean/SSIOrder.lean) | [Proof](results/shapley-rate/PROOF.md) |
| [Kabenyuk’s Question 7 on disjoint group factorizations](results/supersolvable-factorizations/) | Yes. In a finite supersolvable group, every prescribed list of at least three nontrivial factor sizes with the right product admits pairwise disjoint blocks. | [✅](lean/DisjointAnswer.lean) | [Proof](results/supersolvable-factorizations/PROOF.md) |
| [Voet–Sande on spline quadrature, Conjecture 4.1](results/spline-quadrature/) | The upper bound fails on one cubic element with constant density. A regular cubic map also gives a negative weight at a mapped Demko node. | [✅](lean/SplineMapped.lean) | [Proof](results/spline-quadrature/PROOF.md) |
| [Mercaş and Teh’s Question 5.2 on minimum Hamming distance](results/parikh-distance/) | No fixed bound exists. Over four letters there are entire Parikh classes consisting of just two words of arbitrarily large length that agree in exactly six positions. | [✅](lean/ParikhAnswer.lean) | [Proof](results/parikh-distance/PROOF.md) |
| [Amir’s question on majorization by a probability vector](results/entropy-vector/) | A probability vector majorizes its normalized entropy vector whenever the entropy is positive. A symmetric averaging matrix works for every nonnegative concave transform with positive sum. | [✅](lean/EntropyAnswer.lean) | [Proof](results/entropy-vector/PROOF.md) |
| [Barak-Pelleg and Berend’s research question on geometric coupon collection](results/steiner-collection/) | For all sufficiently large projective and affine planes of order $q$, sampling lines takes about $(\log n)^2/(6q^2)$ more draws on average than sampling arbitrary subsets of the same size, where $n$ is the number of points. | [✅](lean/PlaneTime.lean) | [Proof](results/steiner-collection/PROOF.md) |
| [Krotov’s rank question for explicit tilings and switching constructions](results/perfect-code-rank/) | Full rank survives both tilings. Equivalence cannot lower rank for the Schönheim recursion from linear seeds or the 2002 Phelps–Villanueva family. | [✅](lean/SchonRank.lean) | [Proof](results/perfect-code-rank/PROOF.md) |
| [Leonardos, Koki and Melolidakis’s question on mixtures and residual life](results/dgmrl-mixtures/) | Every mixture of a finite family is DGMRL exactly when every mixture of each pair is. In the two-uniform example the lower weight must lie in $[0,7/13]\cup\{1\}$. | [✅](lean/MixtureWeights.lean) | [Proof](results/dgmrl-mixtures/PROOF.md) |
| [The Kroer–Peters question on computing Lindahl equilibria for separable piecewise-linear utilities](results/splc-computation/) | The allocation and price problem is PPAD-complete for every fixed positive rational additive error. Reporting only funding levels to within $0.01$ is PPAD-hard. | [🟡](lean/SplcCopies.lean) | [Proof](results/splc-computation/PROOF.md) |
| [Tie breaking in the reactive clustering rules of Micha, Panda and Varsamis (§3)](results/dynamic-fair-clustering/) | For each fixed $k\ge5$, adaptive insertions defeat every tie policy for LSC and the two GCCC rules under two specified triggers. | [🟡](lean/ClusterPlay.lean) | [Proof](results/dynamic-fair-clustering/PROOF.md) |
| [The exponential remainder in Filmus, Oren and Soundararajan’s Conjecture 5.3 (November 2016)](results/median-voter/) | False for the lower median of normalized uniform draws. Every interior quota interval contains a fixed quota where the error fails to be $o(n^{-2})$ along even sizes. | [✅](lean/FosMedian.lean) | [Proof](results/median-voter/PROOF.md) |
| [Wang and Cheng’s conjecture on the likelihood ratio of exponential maxima (2)](results/parallel-rates/) | False even when all rates increase by one. Counterexamples exist in every dimension $n\ge1\,166\,905$. | [✅](lean/UniformAnswer.lean) | [Proof](results/parallel-rates/PROOF.md) |
| [Micha, Panda and Varsamis on fully dynamic clustering at the exact quota (§7)](results/exact-dynamic-clustering/) | At quota $\lceil n/k\rceil$, factor 190 with 15 exchanges per update is possible exactly when at least $k$ sites are feasible and every zero distance to the feasible set is attained. | [✅](lean/OnlineFairness.lean) | [Proof](results/exact-dynamic-clustering/PROOF.md) |
| [The one-exchange question of Micha, Panda and Varsamis (§7)](results/one-exchange/) | One exchange suffices for constant-factor fairness under insertions. With one exchange per atomic replacement, the worst-case factor is unbounded. | [🟡](lean/InsertionBound.lean) | [Proof](results/one-exchange/PROOF.md) |
| [Lejeune, Rigo and Rosenfeld’s question on automaticity of binomial representatives (§6)](results/binomial-automaticity/) | State lower bounds grow at least as the fifth power of the length for ternary order two and the third power for binary order three. Both examples have polynomial upper bounds. | [🟡](lean/RowsBounds.lean) | [Proof](results/binomial-automaticity/PROOF.md) |
| [Li and Song’s research direction on distinct rational powers (§6)](results/rational-power-factors/) | The largest number of distinct rational powers in a length-$n$ word is $(\varphi/14)n^2+O(n)$ for every alphabet of size at least two, where $\varphi$ is the golden ratio. | [🟡](lean/PowerAnswer.lean) | [Proof](results/rational-power-factors/PROOF.md) |
| [Piciu, Dan and Chirteș’s open problem on residuated lattices (p. 217)](results/residuated-identities/) | The converse of Theorem 3 fails in a known six-element algebra. Six is the minimum, and all minimum witnesses are isomorphic. | [✅](lean/ResiduatedAnswer.lean) | [Proof](results/residuated-identities/PROOF.md) |
| [Araújo et al. on partial inner automorphisms · Problem 7.3](results/partial-inner-automorphisms/) | No. A residually finite semigroup generated by four integer matrices has a partial inner automorphism monoid that fails residual finiteness. | [✅](lean/InnerResult.lean) | [Proof](results/partial-inner-automorphisms/PROOF.md) |
| [Kurz on inverse power indices · Conjectures 1 and 13](results/inverse-power-indices/) | For the target $(3/4,1/4,0,\ldots)$ the total absolute error is at least $1/3$ for Shapley–Shubik and $14/37$ for normalized Banzhaf. The stronger voter-dependent bound also holds. | [✅](lean/InversePower.lean) | [Proof](results/inverse-power-indices/PROOF.md) |

**Previously resolved · excluded from the original results above**

| Problem | Correction | Verification | Proof |
| --- | --- | :---: | --- |
| [Baxter–Shattuck’s vincular patterns](results/vincular-wilf/) | [An earlier-dated proof](#corrections) establishes the counting equivalence. This proof compares legal insertion sites. | ⬜ | [Proof](results/vincular-wilf/PROOF.md) |
| [Code-loop representations](results/code-loop-types/) | [An earlier-dated counterexample](#corrections) uses 50 coordinates. The example here uses 23. | [✅](lean/CodeLoopTypes.lean) | [Proof](results/code-loop-types/PROOF.md) |
| [Dyadic-prefix quantization](results/dyadic-prefix/) | [SCOPE already proved Conjecture 1.5](#corrections). The same argument works from $n=k+1$. | [✅](lean/DyadicAnswer.lean) | [Proof](results/dyadic-prefix/PROOF.md) |

## Verification

[Rebuild the Lean proofs and inspect their axioms](lean/README.md)

| Label | Scope |
| --- | --- |
| ✅ Fully Lean verified | The formal theorem covers the stated result. The entry identifies the Lean version, dependencies and axioms. |
| 🟢 Partial Lean with computer-assisted proof | Lean covers part of the proof. A separate computation is essential. |
| 🟡 Partial Lean | Specified parts are formalized. The rest of the argument is written mathematics. |
| ⬜ Written proof without Lean | The result relies on the supplied written argument. Any auxiliary computations are described separately. |

AI systems developed the proofs and performed independent checks. These results have not been peer reviewed. Each novelty review describes the sources searched and the limits of that search. Corrections and withdrawals will be recorded in the relevant entry.

## Corrections

**12 December 2026 · [Dyadic-prefix quantization](results/dyadic-prefix/)**

We missed [SCOPE’s proof](https://github.com/SCOPE-Science/SCOPE2026/blob/23961eb19f155030e6d50064867c7a68d2cf9ba4/2026/10/12/resolution-of-the-dyadic-permutation-quantization-conjecture--f62919d32f58/RESULT.md) of Gomez et al., Conjecture 1.5, dated 12 October 2026. We withdraw the claim of a new resolution and exclude this entry from the original count. The same adjacent-pair argument gives the $n=k+1$ case. The [Lean proof](lean/DyadicAnswer.lean) and [written extensions](results/dyadic-prefix/EXTENSION.md) remain available.

**11 December 2026 · [Code-loop representations](results/code-loop-types/)**

We withdrew the claim of a new disproof after locating a [rank-seven counterexample](https://github.com/mjkang-estrella/math/commit/cc90695e0b90a3abdd89f91584d3b2ce8f4aeafd) with an earlier Git date. The [rank-four construction](results/code-loop-types/PROOF.md) remains valid and Lean verified. It is excluded from the original results.

**11 December 2026 · [Baxter–Shattuck’s vincular patterns](results/vincular-wilf/)**

We withdrew the claim of a new resolution after locating an [earlier-dated proof of the Wilf-equivalence](https://github.com/FlareZ123/sniper/commit/c28a317e416d7856b962e6ad658c6cfdd261452a). The [written proof](results/vincular-wilf/PROOF.md) remains available for its different refinement by legal insertion sites. We exclude this entry from the catalogue of original resolutions.

Catalogue format inspired by [Cinna Davis’s collection](https://github.com/1337isnot1337/solved-conjectures).
