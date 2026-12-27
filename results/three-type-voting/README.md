# Least integer weights for three voter types

[Catalogue](../../README.md) · [Proof](PROOF.md) · [Every denominator](DENOMINATORS.md) · [Minimum-sum questions](../minimum-sum-voting/README.md)

**🟡 Partial Lean · Unrefereed · 27 December 2026 UTC**

**Every weighted game with three voter types has a least integer representation preserving types.** Assign equal weights to voters who can replace each other without ever changing an outcome. Among all such integer representations, a single vector minimizes every type weight simultaneously. Its quota is forced, and is the smallest feasible quota.

This answers the existence question in [Freixas and Kurz, §6, pp. 26–27](https://arxiv.org/pdf/1103.0868v2#page=26) of [*On minimum integer representations of weighted games*](https://doi.org/10.1016/j.mathsocsci.2013.10.005). They proved the [two-type theorem](https://arxiv.org/pdf/1103.0868v2#page=17) even against competitors free to assign different weights to equivalent voters. Their [examples on pp. 11–12](https://arxiv.org/pdf/1103.0868v2#page=11) show why both restrictions matter here. At three types the unrestricted assertion fails. At four types even the type-preserving assertion fails.

## What is minimized

A coalition wins at or above the quota. For type sizes $n_i$ and per-voter weights $w_i$, minimizing $\sum_i n_iw_i$ minimizes the total assigned to voters. The quota is excluded from that sum. The result implies a unique minimizer for this objective, and indeed for *every* strictly positive linear objective on the type weights. This proves the three-type case of [Conjecture 3.8](https://arxiv.org/pdf/1103.0868v2#page=14). The [minimum-sum results](../minimum-sum-voting/README.md) give arbitrarily many minimizers for every fixed number of types at least five. It remains open here whether four types can have more than two.

There is also a sharp distinction between uniqueness and being least. The [four-type example with a unique sum optimum](../minimum-sum-voting/UNIQUE.md) admits a different representation lowering one weight. By the present result four is the smallest number of types allowing this separation when all representations preserve types.

The real optimization fixes a unit margin, as in [program (6)](https://arxiv.org/pdf/1103.0868v2#page=9). The least real weights can differ greatly from the least integer ones. For example the second game on [p. 27](https://arxiv.org/pdf/1103.0868v2#page=27) has types of sizes $(19,52,65)$, real weights $(200,110,383/5)$ and integer weights $(282,155,108)$. Freixas and Kurz observed denominators $2,3,5$ and suggested unboundedness. [An explicit family](DENOMINATORS.md) realizes **each reduced denominator $d\ge2$ in all three weights** of the unique real optimum. The quota has denominator $d/\gcd(d,2)$.

## Proof

1. [The real optimum](PROOF.md) is common to all positive objectives. If fractional, one tight side is a single profile. After reversing outcomes if necessary, translate that losing profile to zero.
2. [The lattice calculation](LATTICE.md) extracts a triangle of tight winners and uses the residues of an empty lattice tetrahedron to constrain the profile box.
3. [Denominator two](HALF.md), [opposite unit residues](UNIT.md) and [two Farey parents](FAREY.md) exhaust the possibilities. The integer comparison uses profiles throughout the box, including ones that are not tight for the original real optimum.

### Details of the reductions

* A real feasible quota lies in the **unit-margin** interval of the proof. For any competitor with weights $z$ and quota $r$, translation by $v$ changes its quota to $r-v\cdot z$. Complementing profiles and exchanging outcomes changes the quota to $n\cdot z+1-r$. Only the selected vector needs to exhibit both a losing zero and a winning one to force its quota.
* In the [unit-residue argument](UNIT.md), when $c<D$ from the outset the reused $v=y$ calculation needs $i=e<1/D$ and $eb<1$. In the correction step the nonzero loser $(x',1,-k')$ has strictly negative score because zero is the only tight loser. This gives $x'\le k'-2$.
* In the [two-parent comparison](FAREY.md), $A\alpha,D\beta>1$ absorb the possible unit losses in the axis inequalities. If $q/x>k$ with $k$ integral, $q\ge kx+1$, so $q/x<\beta+1/x$ implies $\beta>k$.
* In the [denominator construction](DENOMINATORS.md), $|\det M|=pba(\sum_i v_i/r_i-1)=d$. Hence $d C_i$ are integral, justifying the reduction of the inverse columns modulo the integer lattice. For a direct exchange witness, take all voters except the class of a lighter voter. This coalition meets quota exactly. Replacing a heavier voter by the lighter voter makes it lose.

## A correction that changes the minimum

Take class sizes $(30,13,11)$ and integer weights $(91,210,240)$ with quota $2730$. Here the classes are listed lightest first. The least real weights are $(91/5,42,48)$. An initial vector $(19,44,50)$ gives the same score $569$ to a loser $(23,3,0)$ and a winner $(1,0,11)$. No quota can separate them. The maximizing winner in the two-parent proof raises the correction from $1$ to $2$. The least integer weights are $(22,51,58)$ with quota $660$.

The [exact checker](verify_farey.py) verifies this example and two others, including denominator eight. It enumerates 14,100 profiles and uses the inverse matrix of tight differences to bound all integer competitors that might improve any one coordinate. The [source-example checker](verify.py) separately certifies all five examples from Freixas and Kurz by exact arithmetic. The repeating decimals in examples 1 and 3 are interpreted with the overlines in the original typesetting.

## Context

[Kurz's corrected nine-voter enumeration, Table 5](https://arxiv.org/pdf/1103.1445v2#page=6) reports 13,250 games with two type-preserving sum optima, all with at least five classes. [Kaniovski and Kurz, §6](https://serguei.kaniovski.wifo.ac.at/fileadmin/pdf/awr_index.pdf#page=19) discuss the conjecture about uniqueness at three types. Finite uniqueness checks alone cannot establish simultaneous minimality. The distinction matters for the assertion after program (1) in [Freixas and Kaniovski](https://serguei.kaniovski.wifo.ac.at/fileadmin/pdf/msr_index.pdf#page=6), discussed with the [separate counterexample](../minimum-sum-voting/UNIQUE.md).

## Verification scope

* [TVOriginal](../../lean/TVOriginal.lean) proves the simultaneous real and integer minima and strict type witnesses for the explicit family at every integer $d\ge2$. [TVReal](../../lean/TVReal.lean) proves the exact denominator conditions for all integer rescalings. These statements use the full box of class counts.
* [TVOrder](../../lean/TVOrder.lean) proves the simultaneous integer comparison for an arbitrary finite board **after** the two-parent reduction. It assumes the reduced winner rule, wall inequalities, tight profiles and axis order. [TVSign](../../lean/TVSign.lean) derives that order from rational slice bounds. [TVForbidden](../../lean/TVForbidden.lean) rules out positive-first-coordinate losers under the box, score-gap and ratio hypotheses.
* The full three-type theorem is a written proof. In particular the geometric reductions, the other two denominator branches and the identification of the abstract board with a voting game are outside the formal endpoints. The finite checks support the examples.

From the repository root run

~~~sh
(cd lean && lake env python3 -B check.py TVOriginal TVSign TVForbidden)
python3 -B results/three-type-voting/verify.py
python3 -B results/three-type-voting/verify_farey.py
~~~
