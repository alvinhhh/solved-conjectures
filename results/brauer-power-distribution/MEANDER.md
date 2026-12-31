# An exact meander representation

Here is another way to sample the rank process. It explains the
connection with classical random-walk identities, including where
lattice ties enter.

Let $n\ge1$ and let $\epsilon_1,\ldots,\epsilon_n$ be independent
fair signs. Add independent uniform noises $U_i$ on
$(-1/(2n),1/(2n))$, independent of the signs. Condition on
$$
                \sum_{i=1}^k(\epsilon_i+U_i)>0
                          \quad(1\le k\le n).                   \tag{15}
$$
Now discard the noises. The walk of integer partial sums is
nonnegative. Repeatedly delete all adjacent $+1,-1$ pairs in
parallel, recording the remaining length after every round,
including the original length before round one.

**Proposition.** These lengths have exactly the joint law of the
ranks $r_0,r_1,\ldots$ of the powers of a single uniform labelled
Brauer diagram. Its stable rank is represented by the endpoint
of the integer walk. Its first plateau time is represented by
the largest fall from a running maximum of that walk.

Conditioning the unperturbed walk to be nonnegative would give
different weights. For instance, at $n=2$ the signs $++$ and
$+-$ pass (15) with respective probabilities one and one half.
The resulting stable ranks two and zero occur with probabilities
$2/3$ and $1/3$.

## From cycles to a walk

Use the classical permutation construction for the convex minorant
of a walk. See [Abramson, Pitman, Ross and Uribe Bravo, §§1–2](https://arxiv.org/pdf/1102.0818)
and the references there. We give the short argument so that the
conditioning in (15) is explicit.

Attach the noisy increments to the labels and take an independent
uniform permutation. Condition on positive sum on every permutation
cycle. Join the labels in cycle order as in [the signed-word
description](WORDS.md), using just their signs. The resulting
matching is uniform. Indeed, before conditioning every permutation
with signs has probability $1/(2^n n!)$. For a given unoriented
matching each component admits two orientations. If its integer
sum is nonzero, precisely the orientation of positive sum passes,
regardless of the noises. If its sum is zero, each orientation
passes with probability one half, by symmetry and continuity.
The two descriptions need not have independent survival events,
since their weights enter by addition.
Different components have independent noises. The total surviving
weight of every matching is therefore $1/(2^n n!)$.

Rotate each cycle so its noisy walk stays above the chord joining
its endpoints. The cut is at the minimum after subtracting the
chord. It is unique almost surely, since any two nonempty
disjoint subsets have different averages almost surely. Sort the
rotated blocks by increasing average and concatenate them.
For fixed generic increments the construction is a bijection
from permutations in cycles to linear orders of labels. Indeed
the chords form exactly the lower convex minorant of the ordered
walk. Its vertices recover the individual blocks and hence their
cycles. Positive sums on all cycles mean exactly that every
nonempty noisy prefix is positive, since the first slope is
the smallest prefix average. Before conditioning the linear
order is uniform given the increments. Exchangeability thus
gives precisely (15) after conditioning.

Each individual block has nonnegative integer partial sums when
started at zero, since its noisy chord has positive slope and
the total absolute noise is less than one. Its endpoint is its
nonnegative integer sum. Thus the endpoint of the concatenation
is the stable rank by the signed-word description. A fall that
ends after a block boundary is no larger than the fall to the
end of the block where it started, since all subsequent partial
sums relative to that end are nonnegative. The same holds for
a cyclic interval wrapping around its own block. Hence the
maximum cyclic drop over the components equals the ordinary
maximum fall over the concatenation.

## Why deletion gives all the ranks

In the closed matching, each top hook occurs between consecutive
joins marked $+,-$ and each bottom hook between $-,+$. A through
edge occurs between equal signs. Cutting the through
edges and reversing the order of the two halves, as in (4) of
[the enumeration](PROOF.md), turns precisely those through
edges into the new joins of the smaller closed matching. Traversing
a through edge from top to bottom, between two positive joins,
now traverses its new join from bottom to top, with positive
sign. The opposite traversal has negative sign. All intervening
portions become the connecting paths in the reversed product.
A component without any through edge becomes a discarded circle.

The resulting cyclic word is therefore one sign for each pair of
equal neighbors, in order. Equivalently delete every cyclic $+,-$
pair at once. Indeed a surviving positive sign is the first sign
of a $+,+$ pair, and a surviving negative sign is the second sign
of a $-,-$ pair. This includes constant words of length one, whose
single sign is its own cyclic neighbor.

Deletion preserves nonnegativity of partial sums in each rotated
block, since a deleted pair has sum zero. Every nonempty block
therefore starts with a positive sign at every stage. No deletion
crosses a cut between blocks or the cyclic seam of its own block.
The rank reduction shifts the power ranks one place at each
round. This proves the claim for the entire sequence.

## Relation to the limiting law

A classical Brownian counterpart of the endpoint and drawdown
identity is the Biane–Yor transformation, given in
[Bertoin and Pitman, Theorem 3.1](https://digicoll.lib.berkeley.edu/nanna/record/85958/files/350.pdf?registerDownload=1&version=1&withMetadata=0&withWatermark=0#page=8).
If $B$ is a standard bridge from zero to zero with local time
process $L_t$ at zero, then $M_t=|B_t|+L_t$ is a Brownian meander
and $\inf_{t\le u\le1}M_u=L_t$. In particular $M_1=L_1$ and
$\sup_{t\le u}(M_t-M_u)=\max |B|$. These are the two scalar
statistics in (8). For the meander drawdown itself see also
[Hu, Shi and Yor](https://arxiv.org/abs/1604.04765).

The [rank-process proof](BRIDGE.md) uses a folded return walk.
It proves the limiting law directly and requires no invariance
principle for the $n$-dependent perturbed increments in (15).
