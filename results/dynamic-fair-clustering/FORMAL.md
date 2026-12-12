# From one arrival to a forced violation

[Proof](PROOF.md) · [Both formal theorems](../../lean/CaptureGames.lean) · [Integer checks](check_fresh.py)

The two theorems answer the tie-breaking question in [Micha, Panda and Varsamis, §3](https://arxiv.org/pdf/2612.10239v1#page=7) under the two triggers in [§1 of the proof](PROOF.md#1-what-changes-on-an-insertion). In each theorem, first choose $k$ and a real approximation factor $A\ge 1$. Lean constructs a finite metric, a feasible set containing at least $k$ sites and $k$ distinct seed voters. Only then does the policy choose its initial panel. Every legal initial choice loses.

| Theorem | Budget | When the policy may change the panel |
| --- | --- | --- |
| `ThreeCenters.Fresh.fresh_obstruction` | $k\ge 3$ | A new voter strictly prefers a site along with enough other voters to reach quota at factor one. The policy must process such a proposal if one exists. |
| `FiveCenters.Padded.target_obstruction` | $k\ge 5$ | The old panel fails $A$-proportional fairness on the updated population. The policy may propose any feasible site, or keep the panel. |

The [forcing tree](../../lean/CaptureTrees.lean) has only two constructors. A leaf requires a fairness violation. At an internal node the adversary inserts one legal voter absent from the population. A response must exist, and **each** possible response has its own losing continuation. Earlier moves can affect every choice. The finite set of points bounds the path length because no arrival repeats a point. This is a feedback adversary, with no assertion of a common fixed sequence for every policy.

## What a deletion does

[CaptureEvents](../../lean/CaptureEvents.lean) uses the population **after** the insertion. The quota $q=\lceil n/k\rceil$ stays fixed during deletion, including after some voters leave the capture process. The temporary pool consists of the old panel plus one proposal. The response has size $k$ and must be contained in that pool.

* LSC assigns every voter to a nearest site in the pool. Any tied assignment is allowed. Every omitted site must have load $j$ with $kj<n$. The lemma `short_iff` identifies this with $j<q$.
* In GCCC, an unopened site is eligible at radius $r$ when its closed ball contains at least $q$ remaining voters. An open site in the growing version is eligible as soon as it reaches even one remaining voter. In the truncated version it cannot act again. An event uses a least eligible radius across the whole pool and takes **all** remaining voters in that ball. One may resolve ties in either order, including the old-center priority in [Algorithm 8](https://arxiv.org/pdf/2612.10239v1#page=31). The distances are integers, so the first radius at which an event is possible is an integer. Deletion only removes voters, and an opening empties its entire ball. Consequently no subsequent eligible radius can be smaller.
* With fewer than $q$ voters left, the policy may finish by keeping every opened site and completing the panel from the pool. Any additional visits by already open sites at that point cannot change which completions are possible.

[CaptureExistence](../../lean/CaptureExistence.lean) proves a response exists for **each** rule on a nonempty population and a pool of $k+1$ sites. The assignment loads sum to $n$, so some load is below $n/k$. For either capture rule the number $w$ of voters left and the number $o$ of opened sites satisfy $w+oq\le kq$. While $w\ge q$ there is an unopened site and a least possible event radius. Every event removes at least one voter. At the end $o\le k$, so completion is possible.

The formal reductions use only necessary consequences of a response. In particular, if a site is ultimately omitted it cannot have reached quota at a strictly smaller radius on the voters remaining immediately before any event. [`Sweep.trace`](../../lean/CaptureEvents.lean) proves this for either mode. [CaptureProjection](../../lean/CaptureProjection.lean) transfers the count and trace facts to the ordered list of distinct voters used in [the second target-trigger proof](PROOF.md#a-second-proof-for-the-target-trigger). [FreshPolicies](../../lean/FreshPolicies.lean) transfers them to the fresh game. No converse about abstract traces is needed.

## The finite instance for the fresh trigger

[Section 7](PROOF.md#7-three-centers-under-the-fresh-exact-trigger) illustrates the construction using a shortest-path metric. [FreshSpace](../../lean/FreshSpace.lean) and [FreshMetric](../../lean/FreshMetric.lean) use the following direct variant. Divide all formal lengths by $m+1$ in this description. Take an integer $m>101A$, keep $c=10m+1$, $H=3c+1$ and $r_i=60+i$, and put $R'=m+200$. The nontrivial components have the same sites, core, helpers and specials as in §7.

| Vertices | Height |
| --- | --- |
| $z_i$, goal $o$ | $r_i$, $100$ respectively |
| Core $x_p$, helper $y_{p,d}$ | $60$, $r_d$ respectively |
| Special $f_w$, remote $u$ | $r_w$, $R'$ respectively |

The core, helper and special distances to $z_i$ are exactly the table in §7. For the remote point use $R'+(m-i)/(m+1)$. The goal has distance $100$ to each core and $100$ plus the other vertex's height to a helper, special or remote. All other distinct local pairs use the maximum of the two heights. Each local distance between distinct vertices is between the maximum and the sum of their heights, which gives the triangle inequality through any third local vertex. Different components have distance $4R'$. Distinct nonseed arrivals use separate leaves of length $1/(m+1)$, with a tag bounded by $k(H+10m)$. Every voter has the same additive cost shift toward all feasible sites. At a terminal ready copy, even before counting the leaf on the current cost,
$$
60+m > A\bigl(100+1/(m+1)\bigr).
$$

### Exact order

For every triple of base arrivals, **first** add one voter at each of the $k-3$ extra sites, then insert the three base voters separately. Starting with $kq$ voters the entire block of $k$ insertions has quota $q+1$. Each extra voter already has its preferred site selected. Write $X_p^b$ for a phase-$p$ core in copy $b=0,1$, and $B$ for the original isolated site. [Preparation](../../lean/FreshPrepare.lean) repeats $(B,X_0^0,X_0^1)$ exactly $c$ times, then interleaves
$$
(X_1^0,X_1^1,X_2^0),\qquad(X_2^1,X_3^0,X_3^1)
$$
as a pair repeated $c$ times. The seeds and these insertions give population $kH$. The [assembly lemma](../../lean/FreshGame.lean) constructs this population from the seeds without assuming it as input.

For [each advancing stage](../../lean/FreshOrder.lean), take the fifteen base arrivals of §7 in five consecutive triples. Helper pairs visit copy zero before copy one, in phases $a,a+1,a+2,a+3$ modulo four in the copy of current progress $a$. Remote pairs also visit zero before one. The waiting special is the tenth base arrival and the advancing special is the fifteenth. Extra voters precede every triple, including the last. [FreshRun](../../lean/FreshRun.lean) proves the quiet prefix. [FreshStep](../../lean/FreshStep.lean) proves the last voter creates the unique fresh proposal. The quota stays fixed at that arrival and support increases from $q-1$ to $q$. [FreshEnd](../../lean/FreshEnd.lean) proves termination with an actual block. The alternative five-center examples of §§4–5 are independent illustrations and remain in prose.

The [integer tests](check_fresh.py) enumerate both advancing choices when available and all omitted centers under all three rules for $m=1,2,3$ and $k=3,5$. A voter can be assigned away from a particular site unless that site is uniquely nearest. Hence the unique-nearest load gives the exact minimum for that site. For capture, the checker branches over all events at the first possible radius. Voters of identical cost profile can be grouped since a closed ball removes them together. These small tests check the metric, transitions and terminal counts. They use a separate set of seven actual factors for the terminal strict inequality. Neither Lean theorem uses the tests.
