# How many factor swaps does a transformation need?

[Catalogue](../../README.md) · [Proof](PROOF.md) · [Partial injections](INJECTIONS.md) · [Sharp bound](SHARP.md) · [Lean scope](FORMAL.md)

**🟡 Partial Lean · Unrefereed · 31 December 2026 UTC**

Write a map as $uv$ and replace it by $vu$. The two products count as one step even if they agree. Can we recognize a possible swap from the maps alone? And if several swaps are needed, how much does it cost to keep all the intermediate maps on the original set?

**On an infinite set the least positive number of swaps equals the least positive shift lag.** On a finite set, maps of lag $m$ may need up to $m+\lfloor m/2\rfloor$ swaps. Every integer in this range occurs, even for rooted trees. For partial injections the two minima always coincide.

The [one-step proof](PROOF.md) starts from the two image sets. The [partial injection criterion](INJECTIONS.md) takes a different form because a component can only be a cycle, a ray or a path. The two tests cover the full, partial and injective cases in the questions below.

We write $T(X),P(X),I(X)$ for the monoids of all transformations, partial transformations and partial injections of $X$. Maps act on the right. A primary step $a\sim_p b$ means $a=uv$ and $b=vu$ for elements of the monoid. Write $\sim_p^*$ for the transitive closure. A lag-$m$ shift equivalence, $m\ge1$, consists of maps $g,h$ satisfying
$$
                ag=gb,\quad bh=ha,\quad gh=a^m,\quad hg=b^m.
$$
Existence at some positive lag is denoted by $\sim_w$. For $\sim_c$ require the two intertwining equations with $g\in P^1(a)$ and $h\in P^1(b)$. At a nonzero source the witness must keep every nonzero left multiple of the source nonzero upon right multiplication. At zero the convention is $P(0)=\{0\}$ and $P^1(0)=\{0,1\}$. Without zero every witness is admissible. See [Definition 2.1](https://arxiv.org/pdf/1301.1568v3#page=3).

## Results and scope

* [Araújo, Konieczny and Malheiro, Problem 8.6](https://arxiv.org/pdf/1301.1568v3#page=40) asks for the **single step** on the three infinite monoids. For $T,P$ the [image theorem](PROOF.md) uses an isomorphism between a quotient and a subsystem of the two image maps, with explicit intervals for the permitted numbers of additional predecessors. For $I$ the [path theorem](INJECTIONS.md) uses only component multiplicities and inequalities over finite integer intervals.
* [Araújo, Kinyon, Konieczny and Malheiro, Problem 6.1](https://arxiv.org/pdf/1503.00915v2#page=31) asks for $\sim_c$ as well as $\sim_p$ on uncountable $I(X)$. The [terminal tail criterion](INJECTIONS.md) gives $\sim_c$ by cardinal equalities and treats singular cardinals. In these formulas a finite path is measured in vertices, so unused points have size one. For $\sim_c$ they do not enter the invariants. For a primary step they can serve as partners.
* On each of the three infinite monoids a lag-$m$ pair exists exactly when $m$ primary steps suffice. In particular $\sim_w=\sim_p^*$. For $T,P$ the [interpolation theorem](LAG.md) identifies the smallest intermediate sizes for **prescribed** composites, simultaneously at all stages. It also gives the corresponding rank statement for vector spaces. For $I$ the [path proof](INJECTIONS.md) retains injectivity, including on finite sets.
* On finite sets in $T,P$, if the least positive lag is $m$, the shortest positive primary path in the same monoid has length between $m$ and $m+\lfloor m/2\rfloor$. The [upper bound is sharp for every lag](SHARP.md), already for rooted trees. A [second family](FINITE.md) gives an exact formula at intermediate values, including a lag-two pair on 557 points whose two-step ladders require at least 561 points at the middle stage.

* In the same finite setting, [every intermediate distance occurs](SPECTRUM.md) on all sufficiently large carriers. The [padding criteria](PADDING.md) distinguish deciding a fixed pair of shifts in advance from choosing which arrow to shift after seeing the witnesses.

The argument uses ordinary choice. No finiteness or countability of the branching of a transformation is assumed.

## Relation to previous results

The [1994 paper of Kim and Roush, Definition 1 and Proposition 5](https://dml.cz/bitstream/handle/10338.dmlcz/129517/MathSlov_44-1994-3_6.pdf) treats shift equivalence and strong shift equivalence in semigroups and gives sufficient conditions for their equality. We use the notation of [Araújo et al., (1.9)](https://arxiv.org/pdf/2301.04252v3#page=4). On finite sets [Przybylski, Mrozek and Wiseman, Theorem 7](https://link.springer.com/article/10.1007/s10884-023-10332-9) classify shift equivalence by periods. For closure under swaps in finite transformation monoids see [Kudryavtseva and Mazorchuk, Theorem 10](https://publi.math.unideb.hu/paper/1148/download/10_5486_PMD_2007_3354.pdf#page=8). Their Lemma 11 and Proposition 5 already imply a length bound $\ell(a)+\ell(b)-1$ for closure-equivalent elements in $T_n$, where $\ell(a)$ is the first positive exponent at which successive images agree. Each map reaches a group element in $\ell-1$ steps and these group endpoints are one step apart. Our finite comparison concerns the two minimum lengths for a given pair.

There is a related capacity issue for geometric merge trees. [Pineda Montoya et al.](https://arxiv.org/abs/2612.05838v1) study a cap on the number of leaves along continuous paths in interleaving distance and obtain a sharp factor of two. Here every vertex counts, including those inside unbranched paths. We require a discrete sequence of factorizations within a fixed finite monoid.

For the inverse case, [Kudryavtseva and Mazorchuk, Lemma 14 and Theorem 15](https://publi.math.unideb.hu/paper/1148/download/10_5486_PMD_2007_3354.pdf#page=10) already give the countable matching criterion for a single step and for closure. The countable $\sim_c$ classification is [Theorem 2.14 of *Four Notions*](https://arxiv.org/pdf/1503.00915v2#page=8). For **total injections**, [Mesyan, Theorem 36](https://arxiv.org/pdf/2503.02148v1) gives a classification on arbitrary sets. We allow genuinely partial injections.

### Interpolation and the image construction

For vector spaces, [Chazal, de Silva, Glisse and Oudot, Theorem 3.5 and Proposition 3.6](https://arxiv.org/pdf/1207.3674v3#page=43) already interpolate across a strip using the image of a block map. A related construction works in other categories. [Bubenik, de Silva and Nanda, Proposition 4.2 and Theorem 4.3](https://people.clas.ufl.edu/peterbubenik/files/16m1100472.pdf#page=9) interpolate persistence modules by left and right Kan extensions. Proposition 4.2 explicitly includes the image of their comparison for bicomplete abelian targets. See also [Bergomi and Vertechi, 2019 preprint, Lemma 4](https://arxiv.org/html/1905.09151v1#S3.SS4) for the finite-colimit construction. Here is the connection, independent of any categorical hypothesis in our proofs.

Consider the integer strip of pairs $(i,t)$ with $0\le i\le m$ and $t\equiv i\bmod 2$, ordered by $(i,t)\le(j,t')$ when $t'-t\ge |i-j|$. On the boundary lines $0,m$ place $X,Y$. A vertical advance of two uses $a,b$ respectively. A minimal crossing uses $g,h$. The four lag equations are exactly the commutations and round trips making these rules consistent. The diagram is unchanged by translation of time by two.

At an intermediate point $(i,t)$ the two latest boundary inputs occur at times $t-i$ and $t-m+i$. The two earliest boundary outputs occur at $t+i$ and $t+m-i$. Composing each input with the two outputs gives exactly
$$
               x\mapsto (xa^i,xg),\qquad
               y\mapsto (yh,yb^{m-i}).
$$
Every earlier input factors through the latest input on its own line, and later outputs are determined by the two earliest ones. Thus the comparison from the colimit of past inputs to the limit of future outputs has image precisely $Z_i$ in sets, or the sum of the two images in vector spaces. Translation by two keeps these formulas identical. The elementary proof in [LAG.md](LAG.md) spells out the adjacent maps, simultaneous minimality and the enlargement needed to work inside one prescribed endomorphism monoid. The [finite obstruction](FINITE.md) shows why unrestricted interpolation alone is insufficient for that size constraint.

## Reproduction

[Lean](../../lean/TransLag.lean) proves rigidity of the labelled routes and the exact integer range in the path and counting model. The [scope note](FORMAL.md) explains which steps connect those counts to transformations. The classifications for arbitrary sets and the general upper bound are written proofs.

After [setting up Lean](../../lean/README.md), run `(cd lean && lake env python3 -B check.py TransLag)` from the repository root. From `results/transformation-lags` run the two checks with the Python standard library.

~~~sh
python3 -B verify.py
python3 -OB verify.py
python3 -B verify_paths.py
python3 -OB verify_paths.py
~~~

The first script forms all 729 ordered pairs in $T_3$, 4,096 in $P_3$ and 43,681 in $I_4$. At lengths 1 through 3 it computes the primary paths by relational composition and shift equivalence by testing the four equations. For $T,P$ it compares the image criterion at length one, the recursive lift for the lag and the intermediate-size criterion for paths. For $I$ it compares the path intervals and checks the $\sim_c$ equations against finite component types. It also constructs both trees, the proposed pairs at each candidate excess and all intermediate carriers for six choices of $(q,k)$ through size 33,441. The [second script](verify_paths.py) checks 5,330 lag witnesses in $T_3$ and $P_2$ over lags 1 through 5, testing each split $r+s=m-1$ of the directional guarantee. It builds the sharp examples at lags 2 through 6 and checks the central counts and the first fitting length over the listed shifts. These finite checks do not exhaust arbitrary witnesses for the large trees or prove the general or infinite assertions.
