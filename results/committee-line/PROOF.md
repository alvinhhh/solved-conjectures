# A shortest path preserving all interval lower bounds

[Question and verification](README.md) · [Formal proof](../../lean/CommitteeLine.lean)

## Statement

There are $n\ge1$ voters with strict rankings of $m$ candidates. Committees have size $1\le k\le m$, and a move replaces one winner by one nonwinner. Assume there is a common order of the candidates, the axis, on which each voter's top $r$ names form an interval for every $r$. This is single-peakedness.

**Theorem.** Any two locally stable committees $A,B$ can be joined through locally stable committees in exactly $|A\setminus B|$ moves. The same conclusion holds for PSC, rank-JR and ordinary rank-PJR. In fact one path preserves every listed property shared by the endpoints.

This answers the single-peaked local-stability question at the [end of Dong and Peters, Section 7](https://arxiv.org/pdf/2612.13647v1#page=21). We use their [Section 6](https://arxiv.org/pdf/2612.13647v1#page=20) threshold, including equality. A group of size at least $n/k$ blocks if it strictly prefers the same challenger to every elected candidate. The statement concerns given endpoints and requires no existence theorem.

## Interval exchange

We use the exchange of [Dong, Frank, Peters and Suksompong, Theorem 5.1](https://arxiv.org/pdf/2504.15157v1#page=17). Their result treats justified representation for approval ballots that are intervals. Here we isolate a property of the path that applies to arbitrary lower bounds on the number of seats in each interval.

For any interval $I$, write $w_I(W)=|W\cap I|$. We construct a shortest path satisfying

$$
w_I(W)\ge \min\{w_I(A),w_I(B)\}
$$

for **every** intermediate committee $W$ and **every** interval $I$.

If $A=B$, stop. Otherwise let $x$ be the first name on the axis belonging to just one endpoint. Name that endpoint $A$ for this step, reversing the resulting path if needed. Let $y$ be the first member of $B\setminus A$. It exists because the two endpoints have equal size. Replace $x$ by $y$ in $A$ to give $A'$.

An interval can lose a seat only if it contains $x$ and omits $y$. Such an interval contains no member $z$ of $B\setminus A$, since $x<y\le z$ would force it to contain $y$. Every member of $B$ in the interval therefore remains in $A'$. This proves the bound at $A'$.

Now $|A'\setminus B|=|A\setminus B|-1$. Induction on this distance gives a path from $A'$ to $B$ respecting the new endpoint minima, which on every interval are at least the old minima. Prepend the exchange. Reversals preserve all properties of the path. Its length is optimal since a single exchange removes at most one of the original names outside $B$.

For example, along $1<2<3<4<5<6$, take $\{1,4,5\}$ and $\{2,3,6\}$. Fixing $2$ from the left endpoint gives $\{2,4,5\}$. The next differing name, $3$, belongs to the right endpoint, so the second exchange is built from that end. The resulting path is

$$
\{1,4,5\}\to\{2,4,5\}\to\{2,4,6\}\to\{2,3,6\}.
$$

## Applying the bound

All the constraints below specify a fixed interval and a minimum number of elected names on it. Thus the same path works for all of them simultaneously.

**Local stability.** Fix a group $S$ of at least $n/k$ voters and a candidate $c$. For $i\in S$ let $I_i(c)$ be the candidates ranked at least as high as $c$ by $i$. These intervals all contain $c$, so their union is an interval. Requiring at least one winner in the union says precisely that some voter in $S$ ranks a winner at least as high as $c$. For $c$ elected this holds automatically. For $c$ unelected it rules out exactly the proposed block.

**Proportionality for solid coalitions.** A group $S$ of size at least $\ell n/k$ is solid over $T$ when every member ranks all of $T$ above everything outside $T$. Then $T$ is a top set of each member and hence an interval. The bound required by [PSC](https://arxiv.org/pdf/2612.13647v1#page=3) is $\min(\ell,|T|)$. [Dong and Peters, Corollary 3.2](https://arxiv.org/pdf/2612.13647v1#page=4) and [Example 1](https://arxiv.org/pdf/2612.13647v1#page=5) establish connectivity on arbitrary profiles and show a shortest path can fail there.

**Rank-JR and rank-PJR.** Fix a rank $r$, an integer $1\le\ell\le k$ and a group of size at least $\ell n/k$ whose top-$r$ sets share at least $\ell$ names. Their union is an interval, since they have a common point. Require at least $\ell$ winners in this union. The case $\ell=1$ gives rank-JR, and imposing all these constraints gives ordinary rank-PJR.

[Rank-PJR+](https://arxiv.org/pdf/2612.13647v1#page=3) uses a different premise. A single common **unelected** name can trigger the demand for $\ell$ representatives. Whether this premise holds can change when a name enters or leaves the committee. The interval argument above makes no connectivity claim for that rule.

## Formal statement

The formal axis is a linearly ordered candidate type. A profile records a natural number for every voter and candidate, smaller being better. Use positions $1,\ldots,m$ for each ballot. The predicate `SinglePeaked` requires the rank of a middle name to be at most the larger of the two outside ranks. This is exactly the top-interval property for strict rankings. The proof does not need distinct rank numbers.

`Large` uses $k|S|\ge\ell n$ and nonemptiness. `Path` is generated by a zero-step path at a feasible set, prepending an adjacent feasible set, and reversing a path. `interval_paths` proves the simultaneous interval bound and `Path.lower` proves the universal length bound. The four applications use the original group quantifiers. In `Representation` the set $T$ lists $\ell$ common names, and the parameter `cap` limits $\ell$ to $1$ or $k$.
