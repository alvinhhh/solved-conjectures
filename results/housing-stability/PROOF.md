# Three parameter bounds for stable housing

[Questions and verification](README.md) · [Finite comparisons](verify.py)

## Model

We use [Böhm, Bredereck, Breitkopf, Fluschnik and Kellerhals, §2](https://arxiv.org/pdf/2612.16908v1#page=5). The approval graph is bipartite, with $n$ agents and $m$ units. The units are partitioned into houses. Each agent has one label. Each house $H$ has an initial multiset of labels with counts $c_{H\ell}$. An assignment is a matching on approved edges. It may leave agents and units unmatched.

For a set $S$ of agents residing in $H$, write $v_H(S)$ for the diversity of the initial multiset augmented with their labels. Richness counts the distinct labels. For the Simpson index the score of a nonzero vector $x$ is $-\sum_\ell x_\ell^2/(\sum_\ell x_\ell)^2$. Each unit in $H$ and every resident of $H$ have score $v_H(S)$, even if the unit is vacant. An unmatched agent has score $D(0)$, equal to zero for Richness and $-2$ for Simpson.

Consider the approved pair $(i,u)$, with $u$ in $H$. Put $S'=(S\setminus\{j\})\cup\{i\}$ when $j$ occupies $u$, and $S'=S\cup\{i\}$ otherwise. This is exactly the new resident set in $H$ if $i$ takes $u$, giving up any previous unit and displacing its old occupant. In particular an internal move does **not** add a second copy of the mover. Both parties now receive the same score $z=v_H(S')$. Write $x$ for the old score of $i$ and $y$ for $v_H(S)$.

| Stability sought | Forbidden pair |
| --- | --- |
| Agent | $z>x$ and $z\ge y$ |
| Unit | $z\ge x$ and $z>y$ |

A matching is stable when it has no forbidden pair of the indicated kind. All three results concern decision problems. We use the explicit graph encoding, with length $L$ including all initial labels and counts. Nonnegative counts can be written in binary. Arithmetic has polynomial bit cost. Zero agents or zero units give the empty stable matching, so we can assume $n,m\ge1$.

## 1. A polynomial kernel for Simpson with parameter n + m

**Claim.** Both stability problems for the Simpson index have kernels of bit size polynomial in $n+m$.

Let $J$ be the labels appearing on agents. For each house put $b_H=\sum_\ell c_{H\ell}$ and $B_H=\sum_\ell c_{H\ell}^2$, including labels outside $J$. Given a resident set $S$ with $r$ members, let $t_\ell$ count members of label $\ell$. For $b_H+r>0$ we have

$$
-v_H(S)=\frac{B_H+2\sum_{\ell\in J}c_{H\ell}t_\ell+\sum_{\ell\in J}t_\ell^2}{(b_H+r)^2}.
$$

Give every pair $(H,r)$, $0\le r\le n$, a separate block in a single rational weight vector $w$. Its weights are the coefficients of this expression on the features

$$
\left(1,(t_\ell)_{\ell\in J},\sum_{\ell\in J}t_\ell^2\right).
$$

If $b_H+r=0$ use just the constant 2 in that block, with the other weights zero. Use a further coordinate of weight 2 for an unmatched agent. Thus any score equals $-w\cdot p$ on a nonnegative integer feature vector $p$ supported in one block, or the unmatched coordinate. Each entry is at most $C=n^2$. The dimension $d$ is at most $1+m(n+1)(n+2)$.

Apply [Frank–Tardos weight reduction, as stated in Etscheid et al., Theorem 1](https://arxiv.org/pdf/1507.03439#page=4), once to **all** weights with $N=dC+1$. It gives an integer vector $\bar w$ in polynomial time with $\|\bar w\|_\infty\le 2^{4d^3}N^{d(d+2)}$ and the same sign on all integer dot products whose test vectors have $\ell_1$ norm at most $N-1$. Every difference $p-p'$ has this bound. All comparisons, including equality across different houses and occupancy levels, are preserved. This includes scores after every possible deviation.

Keep the graph, partition, agent labels renamed into $[n]$, indexing convention and reduced weights. This is a polynomial compression into an NP language. For arbitrary tables a witness is a matching, and the verifier checks all approved pairs by evaluating the indicated integer forms. It can reject malformed encodings first. There is no need for arbitrary reduced weights to be realizable as Simpson scores.

To obtain a kernel **of the original problem**, apply a fixed polynomial-time many-one reduction from this language to the specified Simpson stability problem. Such reductions exist by [Theorems 5 and 6 of the source](https://arxiv.org/pdf/2612.16908v1#page=7), which prove NP-hardness for the agent and unit problems respectively. The size of the resulting instance, and therefore its parameter in the explicit encoding, is polynomial in $n+m$. This kernel need not preserve the input houses. The route through NP uses those hardness results only in this section.

## 2. Few agents

**Claim.** With $n$ agents, either stability problem admits a deterministic $(n+1)^{O(n)}L^{O(1)}$ algorithm. It works whenever a house has a common score for all its units and residents determined by its resident set, unmatched agents have a fixed outside score, and scores can be computed and compared exactly in polynomial time.

### Slots and vacant houses

Guess the unmatched agents and a partition of the others into nonempty groups. Each group is a slot for a distinct house, with precisely that group as residents. There are at most $(n+1)^n$ guesses by naming slots.

For every agent $i$ list the houses with an approved unit where entering a completely unoccupied house meets the unit side of the forbidden-pair test. This test compares $v_H(\{i\})$ with $v_H(\varnothing)$. Sort by decreasing $v_H(\{i\})$, with arbitrary consistent ties. Retain the first $n+1$ entries, or all if fewer. Let $P$ be the union of the retained lists.

Guess which slots go to houses of $P$ and their injective assignment there. Each remaining slot must use a house outside $P$. The guess fixes which retained houses are vacant. For every agent, **the retained vacant entries suffice**. If a threatening vacant house was omitted from the list, at least one of the $n+1$ retained entries must be vacant because at most $n$ houses are occupied. Its entry score is at least as large, and it meets the unit test. Thus it too is a forbidden move, with either convention on ties.

Reject the guess if an unmatched agent has a forbidden move to such an entry. For a slot $S$ and candidate house $H$, discard the candidate if any $i\in S$ has such a move from score $v_H(S)$.

### Making the remaining choices independent

Give every remaining slot a disjoint domain of houses by branching as follows. Let $h$ be the number of houses and $b=\max(1,\lceil\log_2 h\rceil)$. Give houses distinct $b$-bit names. For $s$ slots outside $P$ enumerate ordered full binary trees with $s$ leaves, bijections of the leaves with the slots, and a bit position at every internal node. Route each house outside $P$ left or right by the indicated bit, into its unique leaf. Intersect the resulting domains with the candidates still allowed. Named slots in $P$ keep their singleton domains. Use one empty branch for $s=0$.

Any $s$ distinct desired houses can be separated by one branch. Whenever a group has more than one name, split it by a bit on which two names differ and recurse on both nonempty parts. Assign each resulting leaf to its desired slot.

The first guesses have at most $(1+n(n+1))^n$ possibilities after the partition. The tree step costs at most $1+4^n n! b^n$ branches, by the parenthesis encoding of ordered trees. Since $b\le 2(1+\ln h)$ and $x^n\le n!e^x$ for $x\ge0$, the product is $(n+1)^{O(n)}L^{O(1)}$.

### Pruning a branch

Reject on any empty domain. Otherwise give every assigned agent the **maximum score in its slot** over the remaining candidates. Give each unmatched agent the outside score. For a proposed house $H$ of slot $S$ ask whether the agents in $S$ can occupy units of $H$ so that no forbidden move into $H$ exists when

* residents of $S$ use the exact old score $v_H(S)$,
* outside agents use the tentative scores just defined.

This single-house question is polynomial. Reject the candidate if it has fewer than $|S|$ units. For each unit $u$ and each possible occupant $j\in S$ approving $u$, or vacancy, test every approved move to $u$ using $S'$ from the model. The test depends only on this occupant, the specified resident set and the tentative scores. The mover's previous unit need not be known. Forbid the occupant or vacancy if any test gives a block. Match all residents to allowed units, adding one dummy per excess unit, adjacent precisely to units allowing vacancy. A perfect matching is equivalent to passing the local test.

Delete a failing candidate, recompute the maxima and repeat until rejection or no deletion is possible. There are at most $nh$ deletions. A stable assignment consistent with the branch survives every deletion. Its residents are evaluated exactly at their own solution candidate, and its outsiders receive tentative scores at least as large as their true scores. Increasing an agent's old score can only suppress a block. Thus its own matching witnesses the tentative test.

Conversely at a nonempty fixed point, pick a maximizing house for each slot and a passing matching there. The domains are disjoint, so these choices are simultaneous. Every tentative score is now attained. No approved move into an occupied house blocks, and the retained lists rule out moves into empty houses. The resulting assignment is stable. This also handles the branch with no occupied slots.

All remaining work per branch is polynomial, which proves the bound.

## 3. Few units

**Claim.** For either Richness or Simpson, both stability problems have a deterministic $(m+1)^{O(m)}L^{O(1)}$ algorithm.

Guess which units are occupied. Partition the occupied units into classes, with two units in the same class exactly when their occupants have the same label. These are anonymous classes. The identities of the labels are determined by matching later.

### Few possible initial counts

At an occupied unit $u$ of $H$, let $\ell$ be its occupant's label. For Simpson the number $c_{H\ell}$ must occur among the first $m$ **distinct values** in the increasing list of initial counts of labels carried by neighbors of $u$. Any number of labels may be tied at one value.

Indeed, if the claim fails there are at least $m$ distinct lower-count labels, each represented by a neighbor of $u$. At most $m-1$ of those labels occur on other occupied units in the entire assignment. Choose an unused one, $p$, and an approving agent with that label. This agent is unmatched. After removing the current occupant, the house has count $c_{Hp}$ at $p$ and count at least $c_{H\ell}>c_{Hp}$ at $\ell$. Adding one occurrence to a coordinate of size $d$ increases its square by $2d+1$. Replacing the occupant by the applicant therefore strictly lowers the sum of squares at fixed positive total. The unit strictly improves, and the applicant strictly improves over $-2$. This contradicts either stability condition.

For Simpson guess an initial count from those first $m$ values for each occupied unit. For Richness guess only the bit indicating whether its occupant's label occurs initially in that house. Reject inconsistent guesses for the same class in the same house. These data determine all current house scores. In the Simpson formula a class occurring $t$ times in a house with base count $c$ adds $2ct+t^2$ to the initial sum of squares. For Richness add one per class occurring in the house whose bit is zero. The same data give the statistics after removing any one unit's occupant, by decrementing its class count. This works even for a class disappearing from the house.

### Two levels of matching

Let the available labels be exactly those appearing on agents. Test a candidate pairing of class $C$ with a label $\ell$. First check every initial count or bit guessed for $C$ against $\ell$. The agents with this label must fill precisely $C$, each responsible for at most one unit. We also need the test for $C=\varnothing$ to determine whether the label may go unused.

For each agent $i$ with label $\ell$, try each approved own unit $w\in C$ and the unmatched option. This fixes the old score of $i$. For every approved target $u$ in house $H$, compute the score after the move.

1. If $w=u$, nothing changes.
2. Otherwise remove the occupant of $u$ if present, using the class statistics. If $w$ was another unit of $H$, the mover's label is already included and the resulting counts are final.
3. In all other cases add one occurrence of $\ell$ to this house after the removal. Its count before addition is its initial count plus the number of units of $C$ in $H$ other than $u$. For Richness only the positivity of this number is needed.

This determines the deviation score without the identities of any other classes. The key point is that the eventual assignment of labels to classes must be injective. Disallow $w$, including the unmatched option if applicable, if any tested deviation is forbidden.

For this label reject a class larger than its agent set. Otherwise match its agents to the units of $C$ and enough dummies for all excess agents. Only agents permitted to be unmatched may take a dummy. A perfect matching means the pairing passes. In particular the empty class passes exactly when every agent of that label may be unmatched under this choice.

Now match the nonempty classes to distinct available labels using the passing pairings. Reject more classes than labels. Pad the class side with dummy classes to equality, adjacent only to labels passing the empty-class test. Accept this branch if there is a perfect matching.

A stable assignment supplies the guesses and both levels of matching. Conversely take the union of the within-label matchings chosen by the outer matching, ignoring dummies. The domains of agents are disjoint by label and those of occupied units are disjoint by class. The selected labels realize the guessed counts in every house where they occur. Thus the calculated old scores and the deviation scores used in each accepted option are exactly those in the union. Every approved deviation was considered for its agent's chosen option, so the assignment is stable.

There are at most $(m+1)^m$ choices for vacancies and the partition by naming classes, and at most $(m+1)^m$ choices of counts or bits. Testing all pairings uses polynomial time per branch. This proves the claim, including the Richness unit-stability case where the source's reduction rule for agent stability does not apply.

## Consequences and scope

Sections 2 and 3 give fixed-parameter tractability for the smaller of the two population counts. They also give kernels of size $(k+1)^{O(k)}$ for either single parameter $k$. To see this, take a time bound $f(k)L^c$ with $f(k)=(k+1)^{O(k)}$ up to constant factors. Simulate the algorithm for $L^{c+1}$ steps. If it finishes, output a fixed yes or no instance as appropriate. Such fixed instances exist for each problem by the source hardness results. Otherwise return the input, whose length must then be less than $f(k)$. These are consequences of the algorithms. They do not replicate the specific small kernel-size formulas for Richness in the paper.

The [finite checker](verify.py) compares both parameter algorithms with direct enumeration of matchings, recomputing the outcome of each permitted deviation. It varies both stability rules, both indices, initial labels, ties, large counts, internal moves and vacancies. The [verification summary](README.md#verification) distinguishes the Lean theorems from the written reductions.
