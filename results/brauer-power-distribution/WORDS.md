# Reading the index from each closed component

There is a direct test for the index, without forming a power.
Join each bottom point to the top point of the same label. Orient
each cycle in the resulting union of the matching and these new
edges, which we call joins. Reading just the joins, write $+1$ for
a join from bottom to top and $-1$ for the opposite direction.
Reversing the orientation reverses the order and flips the signs.
Choose the orientation with nonnegative sum $d_C$ for each
component $C$. Define
$$
 M_C=\max\left(\{0\}\cup\left\{-\sum_{k\in A}\epsilon_k:
       A\text{ a consecutive interval of the cyclic word}\right\}\right)
$$
where each interval has length at most the length of the word.
If $d_C=0$, this is the range of the partial sums and either
orientation gives the same answer.

**Claim.** The plateau time is $\max_C M_C$, with the empty
maximum equal to zero. The stable rank is $\sum_C d_C$, and
the number of circles in the $j$-th power is
$$
                     e_j=\sum_{C:\ d_C=0}(j-M_C)_+ .           \tag{14}
$$
The actual positive index is the larger of the plateau time and
one. The imbalance $d_C$ is the familiar absolute through-arc
imbalance of the Brauer cycle type. To see this, record the change
of row around the closed cycle. The row changes on the joins must
cancel the row changes on the through arcs, while hooks contribute
zero. See [Shalile, Definition 3.1](https://arxiv.org/pdf/0911.5271)
for this earlier invariant. The cyclic intervals retain the
information needed for the transient.

## Proof

Think of a stack with one copy of the matching at each integer
level. A join of sign $+1$ takes us to the next copy below, and
a join of sign $-1$ to the previous copy above. Thus the successive
levels of matching edges are given by the partial sums of the
periodically repeated word, translated by any integer. This
describes every oriented path in the stack, since the underlying
cycle visits each of its matching edges once.

Restrict to levels $1,\ldots,j$ for $j\ge1$, cutting the joins
to levels zero and $j+1$. At the upper cut, one copy of each
positive join enters and one copy of each negative join leaves.
The net flux is $d_C$. Upper hooks contribute zero to this
difference. Consequently the rank contribution of $C$ is
$d_C+2N_j$, where $N_j$ counts through paths directed from
the lower cut to the upper cut.

Such a path runs from level $j+1$ to level zero when we include
its two cut joins. Hence it produces a drop of $j+1$. Any interval
in the infinite periodic word can be shortened by whole periods
until at most one period remains, without decreasing its drop,
since $d_C\ge0$. Conversely a drop of at least $j+1$ supplies
a subinterval from the starting height to the first visit $j+1$
below it. Start instead at the last visit to the starting height
before that low point. All intermediate levels are then strictly
between these two heights. Translation places the two heights at
$j+1$ and zero, giving a reversed through path. Thus $N_j>0$
exactly when $M_C>j$. At $j=0$ the component contributes its
word length, exceeding $d_C$ exactly when a negative sign occurs.
These assertions give the stable rank and the first time it
is attained. By [the rank reduction](PROOF.md), this is precisely
the first plateau time.

A closed path in the stack must return to the same labelled edge
after a positive number of turns around its component. This forces
$d_C=0$. For such a component one turn already closes, with
matching edges spanning a range of $M_C$ levels. Fixing a specified
edge of the component, its level determines the whole lifted cycle
uniquely. Exactly $(j-M_C)_+$ placements fit, proving (14).

For a linear-time implementation, scan the word twice in succession.
Maintain the maximum prefix height seen before the current step and
record the largest fall from it. Every cyclic interval occurs in
this doubled word and longer intervals cannot improve the answer.
The sum of the word lengths is $n$. This also applies to planar
matchings, with their noncrossing restriction on the initial input.

## The sampling measure

With a uniform labelled diagram the closed cycles are the random
cyclations of [Pippenger](https://arxiv.org/abs/math/0408031).
If the orientations are randomized before normalizing the sums,
one may equivalently sample a permutation of the labels with
probability proportional to $(1/2)^{\#\text{cycles}}$ and give
each label an independent fair sign. In fact the oriented
permutation and signs specify the entire matching: connect the
exit of each join to the entrance of the next one on its cycle.
For a given matching there are exactly two orientations per
component, including a component of one label. The factors cancel,
so all matchings have the same mass. For this construction see also
[Forien et al., proof of Lemma 4.4 at $N=1$](https://arxiv.org/pdf/2306.12102v2#page=16).
This classical sampling description and the cyclic drop test together specify the law to
which [the generating function](PROOF.md) applies.
