# One exchange by serving sparse groups

[Question and verification](README.md) · [Lean policy and criterion](../../lean/GrowingAnswer.lean) · [Finite examples](sparse.py)

## Problem and conventions

Consider individual insertions with a fixed feasible set $F$ and $k\ge1$. At every nonempty population with $n$ labeled voters let $h=\lceil n/k\rceil$. For every eligible group and feasible alternative, some voter in the group must have a panel site at most 126 times as far away as that alternative. All choices use only the current prefix and fixed data. We may begin with any $k$ feasible sites. A policy with a finite proportional fairness factor for every stream exists if and only if $|F|\ge k$ and every allowed voter location at distance zero from $F$ belongs to $F$. Factor **126** suffices with a single exchange. Necessity follows at a single vote, since a finite panel separated from that vote cannot approximate sites arbitrarily close to it.

The original question is [Micha, Panda and Varsamis, §7](https://arxiv.org/pdf/2612.10239v1#page=25), with proportional fairness as in [Definition 2.1](https://arxiv.org/pdf/2612.10239v1#page=5). We use [their §5](https://arxiv.org/pdf/2612.10239v1#page=17) fixed-size blocking idea and the dyadic auxiliary records of [the earlier solution](https://github.com/alvinhhh/solved-conjectures/blob/42e74850e0f9c785f88e299665ff2960c306e0f2/results/one-exchange/INSERTIONS.md). Each voter identity is a separate element. In the set convention, attempts to insert an existing point can be ignored. For distinct identities at the same location we use a pseudometric, so the condition means the existence of a feasible site at distance zero. The [replacement obstruction](REPLACEMENTS.md) uses a different update model.

Use
$$
a=1.0001,\quad \rho=6/5,\quad B=11,\quad K=77/5,
\quad c=27/5,\quad M=245/2 .
$$
Here $B=(1+\rho)/(\rho-1)$, $K=1+(1+B)\rho$, $c=3+2\rho$. For a nonempty group $G$ choose once and for all a feasible site $y_G$ and an enclosing radius $R_G$ at most $a$ times the infimum. If the infimum is zero all locations coincide by the triangle inequality and the hypothesis gives that point as feasible. At a positive infimum there is slack. All groups below are finite. We first describe the proof with every eligible group as a demand, then give a polynomial implementation for finite explicit metrics. Use a fixed choice rule throughout.

## Packing update

At a threshold $q$ maintain a packing of records with pairwise disjoint supporting groups, each of size at least $q$. When a voter arrives, take the smallest-radius group $P$ of size at least $q$ containing the arrival, if any. If a current record meeting it has radius at most $\rho R_P$, leave the packing unchanged. Otherwise discard all records meeting it and insert $P$. A replacement of radius $r$ by $t$ satisfies
$$
d(y_{\rm old},y_{\rm new})\le r+t\le B(r-t)
$$
because $r>\rho t$. Consequently for every point $x$ and $J\ge B$ the quantity $d(x,y)+Jr$ cannot increase along a succession of replacements.

Maintain these packings for every power of two, independently of the changing quota. Two consequences will also be used at the start of an epoch.

1. **Coverage at a fixed threshold.** If a ball at a feasible site $y$ of radius $D$ contains at least $q$ voters, consider the last arrival in any $q$ of them. Then $R_P\le aD$. Either $P$ is inserted or a blocker $Z$ meeting it exists with $R_Z\le\rho R_P$. In both cases, taking $Z=P$ in the insertion case, a shared arrival followed by a shared voter gives $d(y,y_Z)\le D+2R_P+R_Z$. Following successors gives a present record $Q$ with
$$
d(y,y_Q)+K R_Q\le E D,\qquad E=1+(2+(1+K)\rho)a .
$$
2. **Overlap at a fixed threshold.** Suppose $|G|\ge q$ and fewer than $2q$ voters lie within $cR_G$ of $y_G$. Then some current record $S$ meets $G$ with $R_S\le\rho R_G$. At the last arrival in $G$ the proposal $P$ meets $G$ and $R_P\le R_G$. A blocker $S$ meets $P$, so every voter in it lies within $R_G+2R_P+2R_S\le cR_G$ of $y_G$. If $S$ were disjoint from $G$, their union would contradict sparsity. If a witnessing $S$ is replaced by $S'$, then $R_{S'}<R_S/\rho\le R_G$. The same argument uses $R_G+2R_S+2R_{S'}\le cR_G$. Sparsity at the final time implies it at all earlier times since voters only enter. The proof uses only the current packing for this induction.

## Panel invariant

Let $b$ be the greatest power of two at most $h$. The **large** records have thresholds at least $4b$. All must be served within $B$ times their respective radii. The **middle** records have threshold $2b$. Each also requires service at $B$ unless there is a current large record $T$ with
$$
d(y_S,y_T)+B R_T\le K R_S .
$$
In particular all large and middle records are served at $K$. If a large witness is replaced the inequality persists by the movement bound. An old nonrequired middle record cannot become required upon insertion while it stays in its packing.

A group $G$ with $|G|\ge h$ is **sparse** when fewer than $2b$ voters lie within $cR_G$ of $y_G$. Keep one auxiliary packing of **bases** of size at least $b$, separate from the dyadic records. For each sparse group there must exist at least one base $S$ such that
$$
S\cap G\ne\varnothing,\qquad R_S\le\rho R_G,\qquad d(y_S,\text{panel})\le K R_S.
$$
Only existence per group is required. Unserved bases may be discarded. No assignment history or stored suppression certificate is needed.

At every update first raise $h$ if necessary on the old population. Within an epoch no new requirement results. If $b$ doubles, the new middle and large records were all large. Use the current packing at the new threshold $b$ for the new bases. They were previously middle and hence are served at $K$. Fixed-threshold overlap supplies all sparse witnesses. This starts the new epoch with the same panel. Initially the epoch with $h=b=1$ begins on an empty population.

Now insert the voter and update every dyadic packing. Discard unserved bases and update the remaining bases by the packing rule once at threshold $h$. Existing bases may be smaller than $h$ but have size at least $b$. Every group still sparse from before retains its witness unless the witness is replaced. If replaced, the overlap proof applies since the two disjoint sets in the contradiction would each have at least $b$ voters. A newly eligible sparse group contains the arrival and the same proof supplies its witness at birth. Every newly inserted base and record contains the arrival. Adding the chosen singleton site serves each of them at factor at most $1+a<B$, since its chosen radius is at most $a$ times the distance from the arrival to any feasible center. This needs no monotonicity of the fixed radii. Thus all requirements hold temporarily with at most $k+1$ sites.

## Why a site can be deleted

If there are $k+1$ sites and none can be dropped, each site is essential for some required large or middle object or for the existential requirement of some sparse group. Choose one such private object for each site. For a sparse group choose one serving base. No other site can serve that same base, and bases chosen for different private sites are distinct. Let the counting group be the sparse group itself in this case, and the record support otherwise.

* Two sparse counting groups cannot meet. Write $R$ for the larger radius and $y$ for its center. Their centers are within $2R$ if they meet. Each serving base lies inside distance $(1+2\rho)R$ of its own group's center by overlap. Both disjoint bases would therefore lie in the $cR$ ball at $y$, contradicting sparsity.
* Middle supports are disjoint. If a required middle of radius $s$ and a large of radius $t$ meet, then $t>\rho s$ or the middle would have a large witness. The middle serving site lies within $(B+1)s+t\le Bt$ of the large center. That contradicts privacy of the other site.
* Suppose a sparse group of radius $R$ meets a private higher record of radius $t$. For $t\le(1+\rho)R=11R/5$ the entire higher support lies within $R+2t\le cR$, already at least $2b$ voters. Otherwise the sparse group's serving site is within $[2+(1+K)\rho]R+t$ of the higher center. Since $2+(1+K)\rho=21.68\le (B-1)(1+\rho)=22$, this is at most $Bt$. Again privacy fails.

Each private sparse or middle object charges one unit to every voter of its counting group. A private large object at threshold $q$ charges $h/q$ to every voter in its support. Only the large charges can overlap. Each voter receives at most one per level and their sum is bounded by $h/(2b)<1$. All sites together charge at least $(k+1)h$, exceeding $n\le kh$. This contradiction proves deletability. Delete any site preserving the requirements, with no reassignment history needed. The new panel has exactly $k$ sites and differs by at most one exchange.

## Guarantee

If an eligible group $G$ is sparse it is served at distance at most $[1+(1+K)\rho]R_G$ from its center by its base. Otherwise the $cR_G$ ball at its center contains $2b$ voters. Fixed-threshold coverage and service at $K$ on the middle level give distance at most $cER_G$. The exact inequalities are
$$
1+(1+K)\rho=20.68,\qquad cE=122.4837072<M,\qquad 2+(M+1)a=125.51235<126 .
$$
For a coalition with feasible alternative $y$, let $D$ be the greatest distance to $y$ among its members. Its radius $R$ is at most $aD$. The coalition center lies within $D+R$ of $y$, so a member at distance $D$ has panel cost at most $2D+(1+M)R\le126D$. This also covers $D=0$.

## A policy for every initial population

Start with any finite population by processing its voters in a fixed order before the first output. Call a panel viable if it has exactly $k$ feasible sites and there exist packings witnessing the invariant. Every population thus has a viable panel, and every viable panel at the old population has a viable successor at the new one using at most one exchange. Fix one initial choice for every population and one such transition for each old population, old panel and new population. This defines one policy before the stream is chosen. No update uses a future arrival. An unchanged population keeps the same panel. In [GrowingAnswer](../../lean/GrowingAnswer.lean) these choices need not be computable.

## Polynomial version

For explicit finite sites use exact minima. At birth $j$ choose just one proposal for each size $m$ minimizing the feasible radius among groups of that size containing $j$. Scan centers and sort earlier voters by distance. For level $q$ the size-$q$ proposal suffices, since these optimal radii are nondecreasing in the size. Retain only the proposals of size at least the current quota as demands. Fixed-threshold coverage still uses an arbitrary $q$-subset in the ball as a competitor. Overlap for the selected demands works unchanged. Checking the invariant after any tentative deletion is polynomial. For an arbitrary coalition of size $m$, the retained proposal from its last birth at size $m$ has radius at most $D$ and has a common voter with it. Thus the same $2D+(1+M)R$ estimate applies. Indeed let $i$ be the common voter and $j$ a farthest member of the original coalition from its alternative $y$. Then $d(j,i)\le 2D$, and $i$ is within $(1+M)R$ of the panel by the retained demand of radius $R$. There are at most $n(n+1)/2$ birth proposals to store. The dyadic packings above $n$ are empty. For the rest, one can scan the supports for blockers, compare the large and middle records, and scan all current demands and bases after each candidate deletion. This stateful implementation and its complexity analysis are separate from the Lean existence proof.
