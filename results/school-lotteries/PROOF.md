# When correlated tie-breaking improves deferred acceptance

We study whether a single joint draw of school priorities can weakly improve student-proposing deferred acceptance across every complete preference profile, with a strict gain somewhere. [Csáji and Pejó, *Improving Random Serial Dictatorship through Correlated Lotteries*, §7.4, question 3](https://arxiv.org/pdf/2612.20677v1#page=29) ask which other mechanisms can improve through correlation, explicitly mentioning deferred acceptance. We give a positive answer for a class of school priorities, with an exact criterion for when the improvement is possible. The separate balanced-market question about random serial dictatorship, question 1, remains outside this result.

The lottery is chosen before students report. It preserves the entire distribution of the strict priority order at each school. At every preference profile, every student's probability of receiving one of their first $j$ choices weakly increases, for every $j$. The increase is strict whenever that event can vary with the tie-breaks. Even preserving the joint law at every proper subset of schools can permit a strict improvement.

## 1. Model and theorem

There are $m\ge2$ schools with one seat each, $m$ distinct students called owners, one per school, and $r\ge1$ other students called outsiders. Write $n=m+r$. Identify each school with its owner. Students may submit any strict ranking of all schools and prefer every school to being unmatched.

At school $s$ the owner $s$ is alone in the highest priority tier. The next tier $B_s$ contains at least one outsider and any subset of the other owners. Lower priority tiers are arbitrary. Priorities are fixed independently of student reports.

A matching is **weakly stable** if no student prefers a school that has a vacancy or assigns its seat to a student of strictly lower priority. A strict refinement orders each tied tier. The baseline breaks each tie uniformly and independently, within and across schools, and runs student-proposing deferred acceptance (DA). A **coupling** draws a tuple of strict refinements independently of reports, preserving the baseline law of the whole strict order at each school. We use DA with those refinements. The comparison is by stochastic dominance for the reported rankings, simultaneously at every profile. A top set consists of the first $j$ schools in one student's ranking, $1\le j\le m$. Weak improvement at a profile requires that no student's probability for any such set decreases. Strict improvement at that profile additionally requires some strict inequality.

Form a directed graph $G$ on the owners, with arc $i\to s$ if $i\in B_s$ is an owner. A directed simple cycle is a **trading cycle** at a profile if each of its owners strictly prefers the successor's school to its own.

**Theorem 1.** A coupling that weakly improves the baseline at every profile and strictly improves it somewhere exists if and only if $G$ contains a directed cycle. There is a single coupling with the following sharper property. For every profile, student and top set, its probability strictly increases exactly when membership of the DA assignment in that top set varies across strict refinements. In fact, for a fixed profile the following conditions are equivalent.

1. The profile has a trading cycle in $G$.
2. This single coupling gives a strict improvement at the profile.
3. Some lottery over weakly stable assignments gives a strict improvement at the profile, even allowing the lottery to be chosen after seeing the reports.

With stability dropped in condition 3, the corresponding criterion is a trading cycle in the **complete** directed graph on owners.

Every realization of the proposed mechanism is strategy-proof for students and stable for the drawn strict priorities, hence weakly stable for the original priorities. Under both mechanisms the set of assigned students is always the set of owners. The result compares student lotteries under DA and makes no claim of Pareto efficiency of each realized assignment.

## 2. Two schools

Take two schools $A,B$, each ranking its owner first and tying all $n-1$ other students. Both owners must obtain seats. Otherwise an unmatched owner would block at its own school. Thus all outsiders are unmatched.

The owners can exchange schools only if both prefer the exchange and each beats every outsider at the destination school. Conversely, if these conditions hold, DA makes the exchange. Each owner applies to its preferred school and neither can be displaced by an outsider. In all other cases each owner receives its own school.

Each owner wins the residual tie at the other school with probability $p=1/(n-1)$. Independent tie-breaking therefore yields exchange probability $p^2$ when both want to exchange. Instead, draw one uniform rank from $1,\ldots,n-1$ for both owners in their respective residual ties, and fill the other positions uniformly at each school. Both strict priority orders are marginally uniform within the tie. The exchange probability is now $p$, the largest possible joint probability of two events with probability $p$.

Thus on every profile where the owners want to trade, both first-choice probabilities increase by

$$
p-p^2=\frac{n-2}{(n-1)^2}.
$$

On every other profile the assignment is unchanged. For $n=3$ both first-choice probabilities when a trade is desired rise from $1/4$ to $1/2$. More generally, if each owner's rival belongs to the respective second tier, the two winning probabilities are $1/|B_A|,1/|B_B|$. Their minimum is attainable by using one common uniform draw for the two win events, then sampling conditionally at each school. It is again optimal. If a rival is absent from a second tier, exchange is impossible.

**Comparison with a common lottery.** Multiple tie-breaking (MTB) uses independent school lotteries. Single tie-breaking (STB) orders all students by one uniform random permutation and uses that order within every tie. The induced orders on disjoint tiers of one school are independent and uniform, so STB preserves the same school marginals. With full residual ties and owners who want to trade, both owners beat every outsider under STB exactly when they occupy the first two positions of the common permutation. The exchange probabilities are therefore

$$
\Pr_{\rm MTB}=\frac{1}{(n-1)^2},\qquad
\Pr_{\rm STB}=\frac{2}{n(n-1)},\qquad
\Pr_{\rm opt}=\frac{1}{n-1}.
$$

For a separation even when STB gives no gain, take owners $1,2$, distinct outsiders $x,y$, and $B_1=\{2,x\}$, $B_2=\{1,y\}$. Each owner prefers the other school. The two comparisons involve disjoint pairs, hence are independent under STB. Both STB and MTB give exchange probability $1/4$. One common fair bit deciding whether both visiting owners win or both lose gives $1/2$.

## 3. What a strict priority order permits

For completeness, recall the standard DA facts summarized in [Aziz, Biró, Csáji and Demeulemeester, p. 2](https://arxiv.org/pdf/2602.10679v2#page=2). Students propose in preference order, and each school keeps its highest-priority applicant so far and rejects the others. A rejected student cannot later displace the final occupant, proving stability. The final matching is student-optimal among stable matchings for the strict priorities. Indeed, fix a stable matching and consider the earliest rejection of a student by the school assigned to that student in the fixed matching. The student held instead has higher priority there and must prefer it to the fixed assignment, since a more preferred assignment would have required an earlier rejection. This contradicts stability of the fixed matching.

We also give the incentive argument. Fix strict priorities and all other reports. Suppose a misreport by $i$ obtains a school $s$ preferred to the truthful outcome. In the truthful run $i$ was rejected by $s$. Truncate the truthful list immediately after $s$. The run up to that rejection is unchanged, and the resulting matching $M$ leaves $i$ unmatched. Write $M'$ for the matching under the misreport. Both are stable for their respective lists.

In $M$, school $s=M'(i)$ must hold a student $j$ of higher priority than $i$. Otherwise $i$ blocks at $s$. In $M'$, student $j$ must receive a school strictly preferred to $s$, or $j$ would block at $s$. Repeat with this new school. Each step follows a student's $M'$ edge and then the school's $M$ edge, and the same two stability arguments force another step since all students other than $i$ have unchanged lists. A path starting at the $M$-unmatched student $i$ cannot repeat a vertex, since the edges in each matching are disjoint. This is impossible in a finite market. Truncation here is only a proof device. Thus DA is strategy-proof for each fixed draw. This applies also to any report-independent coupling. A blocking pair under the original strict priority comparisons would block in every refinement, so stability for a drawn refinement implies weak stability for the coarse priorities.

For any strict refinement, stability gives each owner a seat weakly preferred to its own, since it has top priority there. All seats therefore go to owners, and all outsiders are unmatched. Every outsider would prefer any school to being unmatched. Define

$$
E_s=\{i\ne s\mid i\text{ is an owner ranked at }s\text{ ahead of every outsider}\}.
$$

Any nonowner assigned to $s$ must lie in $E_s$, or a higher-priority outsider would block. Because $B_s$ contains an outsider, $E_s\subseteq B_s$. The assignment of owners to schools is a permutation, so each nontrivial cycle of that permutation is a trading cycle of $G$. In particular, if the profile has no trading cycle, every refinement yields the endowment matching.

**Support of the baseline.** In fact the weakly stable assignments at a fixed profile are exactly the permutations given by vertex-disjoint families of trading cycles, with everyone else at the endowment. Necessity follows by the same argument for the coarse priorities. Every owner must receive at least its own school and a recipient below the second tier would be blocked by an outsider in that tier.

Conversely, for any such family place the incoming owner first in each traded school's second tier and an outsider second. At every remaining school place an outsider first in that tier. Complete all other positions arbitrarily. The proposed permutation is stable for these strict orders. Each traded school ranks only its own owner above its recipient, and that owner prefers the trade. Every untraded school holds its own owner. The only possible recipients at any school under a stable assignment for these orders are its own owner and, where present, its specified incoming owner, by the description of $E_s$. Student-optimality therefore forces DA to realize the whole family. Each refinement has positive baseline probability. This proves equality of the baseline support and the weakly stable set, including the endowment from the empty family.

## 4. Coupling along a cycle

Write $t_s=|B_s|$ and $u_s=|B_s\cap\{\text{outsiders}\}|$. Under independent uniform tie-breaking,

$$
q_s=\Pr(E_s=\varnothing)=\frac{u_s}{t_s}.
$$

For a specified owner $i\in B_s$, which implies $t_s\ge2$,

$$
d_s=\Pr(E_s=\{i\})=\frac{u_s}{t_s(t_s-1)}.
$$

The first event requires an outsider first in the second tier. The second requires $i$ first and an outsider second.

Fix an oriented simple cycle $C$ of $G$, of length $k\ge2$, with predecessor map $a(s)$ and successor map $b(i)$. Consider the event $R_C$ defined by the following restrictions.

* For $s\notin C$, require $E_s=\varnothing$.
* For $s\in C$, require $E_s=\varnothing$ or $E_s=\{a(s)\}$.

This event depends only on the drawn priorities. It is a product of local events, with probability

$$
w_C=\prod_{s\notin C}q_s\prod_{s\in C}(q_s+d_s)>0.
$$

Conditionally on $R_C$, the indicators $Z_s=\mathbf 1\{E_s=\{a(s)\}\}$ at cycle schools are independent with

$$
p_s=\Pr(Z_s=1\mid R_C)=\frac{d_s}{q_s+d_s}=\frac{1}{t_s}\in(0,1/2].
$$

**The conditional DA outcome.** On $R_C$ the only possible nontrivial permutation cycle is $C$ itself. If any $Z_s=0$, or if $C$ is not a trading cycle at the reported profile, DA gives the endowment. If all indicators are one and all owners on $C$ prefer the trade, assigning the cycle and leaving all other owners at home is stable for the strict refinement. Each recipient outranks every outsider. At a cycle school the only student above its recipient is its own owner, who prefers the trade. Other schools hold their owners. This matching improves on the endowment for every owner on $C$, so student-optimality gives exactly this matching under DA.

**The change in the lottery.** Keep the independent draw unchanged outside $R_C$. Inside $R_C$, draw one $U$ uniformly on $[0,1]$ and set $Z_s=\mathbf 1\{U\le p_s\}$ for all $s\in C$. Given these bits, draw the strict orders independently from their original local conditional distributions. At each off-cycle school use its conditional law given $E_s=\varnothing$.

This preserves the conditional distribution of each entire strict order given $R_C$. The probability of $R_C$ and the law outside it are unchanged, so every school retains its original marginal distribution. The all-one probability in $R_C$ rises from $\prod_{s\in C}p_s$ to $\min_{s\in C}p_s$. This is the largest possible value with those conditional bit marginals.

For every profile at which $C$ is a trading cycle, the only change to the assignment distribution is a transfer of probability

$$
\delta_C=w_C\left(\min_{s\in C}p_s-\prod_{s\in C}p_s\right)>0
$$

from the endowment matching to the cycle matching. For any other profile the assignment distribution does not change. The transfer weakly improves every student's lottery at every profile.

## 5. A single lottery for all profiles

If $G$ has no directed cycle, the necessary condition from Section 3 proves impossibility. Use the independent baseline itself for the simultaneous weak guarantee in this case. Otherwise choose a simple directed cycle with positive probability $\lambda_C$ for every such cycle and apply its coupling from Section 4. The choice is made independently of the reports. This is a mixture of separate lotteries, so overlaps between the events $R_C$ require no disjointness assumption.

For owner $i$ and top set $T$ the increase in probability is

$$
\sum_{\substack{C\text{ trading at the profile}\\ i\in C}}
\lambda_C\delta_C\left(\mathbf 1\{b_C(i)\in T\}-\mathbf 1\{i\in T\}\right).
$$

Every summand is nonnegative. Outsider probabilities are unchanged. Any graph cycle can be made a trading cycle by a suitable preference profile, proving strict improvement somewhere.

For the sharper claim, suppose the event of receiving a school in $T$ varies across refinements. The student is an owner $i$. The endowment occurs with positive probability because every $E_s$ can be empty simultaneously. Since no owner ever does worse than its endowment, we must have $i\notin T$. Some refinement gives $i$ a school in $T$. The permutation cycle containing $i$ in that refinement is a trading cycle $C$ with $b_C(i)\in T$, so its summand is strictly positive. Conversely, a constant event has the same probability under every lottery over weakly stable assignments, by the support result in Section 3. Thus the single coupling gives strict gains at all cutoffs where any weakly stable lottery could do so. In particular the fixed-profile conditions are equivalent. A trading cycle permits a strict gain, the constructed lottery is weakly stable in every realization, and in the absence of a trading cycle the endowment is the unique weakly stable assignment.

For the unrestricted comparison, any dominating lottery must still give each owner at least its own school with probability one. This follows from the baseline probability of one at the cutoff containing that owner's own school and all better schools. Thus only owners can receive seats and every nontrivial permutation cycle must trade along preferred edges, now without any priority restriction. If no such cycle exists even in the complete graph, only the endowment is possible. If one exists, redirect the positive baseline mass on the endowment to the permutation implementing that cycle alone. This strictly improves the baseline at this profile. This argument imposes neither stability nor an incentive requirement on the unrestricted alternative. For example, when each of two owners prefers to exchange but both second tiers contain only outsiders, the unrestricted exchange helps both and is blocked at both schools. This completes the proof of Theorem 1.

One can sample a lottery giving every cycle positive weight without listing cycles. Draw a length uniformly from $2,\dots,m$, then a uniform ordered tuple of distinct owners of that length. If the tuple does not form a directed cycle, retain the independent draw. Otherwise apply the cycle construction. The extra probability of the independent draw only scales the gains. For exact sampling one may replace $U$ by a uniform integer on a common multiple of the denominators of the $p_s$. Conditional orders inside $R_C$ are easy to sample by fixing the required first name or first two names of the second tier and uniformly permuting the rest.

## 6. An improvement invisible to all smaller groups of schools

A stronger independence constraint still permits gains. Fix a $k$-cycle $C$ and keep the same event $R_C$. Let $P(z)$ be the independent conditional probability of the bit vector $z\in\{0,1\}^C$. Put $p_*=\max_{s\in C}p_s$ and

$$
\varepsilon=\left(\prod_{s\in C}p_s\right)\frac{1-p_*}{p_*},
\qquad
P'(z)=P(z)+(-1)^{k-\sum_s z_s}\varepsilon.
$$

When probability is subtracted, at least one bit is zero. The mass of that vector is the all-one mass multiplied by the product of $(1-p_s)/p_s$ over zero bits. All these factors are at least one, and each is at least $(1-p_*)/p_*$. Hence $P'(z)\ge0$. Summing over any one bit cancels the signed term, so the law is normalized and every proper marginal is unchanged.

Use $P'$ inside $R_C$ and sample the strict orders conditionally as before. Every collection of schools missing at least one member of $C$ retains its entire original joint law, even including the schools outside $C$. Indeed the conditional orders are drawn independently given the bits, and the observed bits have their original joint distribution. The law outside $R_C$ is untouched.

The conditional all-one probability rises to $\prod_{s\in C}p_s/p_*$. This is optimal subject to preserving the proper conditional marginals, since omitting a bit with parameter $p_*$ gives precisely this probability for the remaining bits all being one. The unconditional gain in cycle probability is $w_C\varepsilon$ whenever the cycle is desired by all its members. In particular, if $G$ has a directed cycle through all $m$ schools, DA can be improved while every $m-1$ school orders remain jointly independent with their original distributions.

This last construction need not improve every variable cutoff. For example, take $m\ge3$ and two owners who prefer only each other's school to their own, with every other owner ranking its own school first. Give both trading owners access to the other's second tier. Outsider rankings are arbitrary. All other owners must keep their seats. The exchange occurs exactly when each of the two owners beats all outsiders at the other school. Its probability is fixed by the joint priority law of those two schools. Thus preserving every pairwise law already prevents a gain on this profile, even if the independent exchange probability lies strictly between zero and one.

## 7. Exactly how much independence can be retained

The cycle construction extends to an exact criterion for preserving the joint distributions at any prescribed number of schools. Fix $1\le h\le m$. Require the joint law of the entire strict priority orders at every set of at most $h$ schools to agree with the independent baseline. Reports must still play no role in selecting the lottery.

**Theorem 2.** A lottery satisfying this requirement that weakly improves DA at every profile and strictly improves it somewhere exists if and only if some set $S$ of more than $h$ vertices has both of the following properties.

1. Vertex-disjoint directed cycles in $G[S]$ cover $S$.
2. Some vertex of $S$ can be reached from every vertex of $S$ along directed paths in $G[S]$.

If no such set exists, every lottery satisfying the joint distribution requirement gives every student exactly the baseline assignment probabilities at every profile. For $h=m-1$ the criterion asks for a directed cycle cover of $G$ and a unique sink strongly connected component. A cycle through all schools suffices but is unnecessary.

### Why a large set of this kind is necessary

Fix a profile and an owner $i$ with a top set excluding its own school. All remaining cutoffs are constant, apart from other choices of such an owner and top set. For a matching $M$ in the support described in Section 3, let $D(M)$ be its moved owners. This is also its set of schools receiving someone other than their owner.

Consider the event that $M$ is stable under the drawn strict priorities. It depends only on the orders at schools in $D(M)$ since every other school holds its first-priority student. Call $M$ a witness if it gives $i$ a school in the top set and every vertex of $D(M)$ can reach $i$ in $G[D(M)]$. The set of candidate witnesses is determined by the profile and the coarse priorities, before the draw.

The DA cutoff event is the union over these witnesses of their strict stability events. One inclusion follows from student-optimality. For the other, let $N$ be a DA outcome meeting the cutoff. Take $A$ to consist of the vertices of $D(N)$ that can reach $i$ in $G[D(N)]$, including $i$ itself. This set is a union of whole permutation cycles of $N$, since every vertex on a cycle reaches all others on it. Keep those cycles and return all other owners to their own schools. The result is still stable for the strict orders. A school outside $A$ holds its owner. At a school in $A$ the only potential new blocker would be an owner returned home, and that owner has no arc to the school by the definition of $A$. It is therefore below the second tier and cannot outrank the retained recipient. The resulting matching is a witness, since every path used to reach $i$ stays in $A$.

Now take any nonempty family of witnesses and intersect their strict stability events. If this intersection is nonempty, pick a draw in it and let $N$ again denote its DA outcome. Student-optimality forces **every** owner moved by any witness in the family to move in $N$, since each such owner strictly gains over the endowment in that witness. The paths to $i$ in the witnesses show that the union of their moved sets is contained in the set $A$ just defined for $N$. This $A$ has both properties of Theorem 2.

If no qualifying set is larger than $h$, the intersection thus depends on at most $h$ schools, namely the union of the witnesses' moved sets. An empty intersection event has fixed probability zero. By finite inclusion-exclusion the whole DA cutoff probability is fixed. This proves the necessity and the stated invariance.

### Constructing a lottery from a cover

Choose a qualifying $S$ with $|S|>h$ and a cycle cover of it. Contract each cover cycle to one vertex and take the cycle containing the common reachable vertex as root. Each other cycle has a path to the root. Choose one outgoing arc to a cycle one step closer to the root in directed distance. This gives a tree directed toward the root. For each nonroot cycle $L$, retain the corresponding original arc from an owner $v_L$ of $L$ to a school $s_L$ in its parent cycle. For a school $s\in S$ write $a(s)$ for the incoming owner along its cover cycle.

At every school $s\in S$ fix two specific strict refinements. In the first, called zero, place an outsider first in $B_s$. In the second, called one, put all the owners $v_L$ with $s_L=s$ first in $B_s$ in some fixed order, then $a(s)$, then an outsider. Complete all unspecified positions consistently with the coarse priorities. The two orders exist by the hypotheses. At each school outside $S$ fix one strict refinement with an outsider first in the second tier.

Condition on the event $R$ that every school draws one of its specified orders. This event has positive baseline probability and its bits on $S$ are independent fair coins, since each full strict refinement at a given school has the same baseline probability. Replace the conditional law by the uniform distribution over vectors with an even number of zero bits. Keep the mass of $R$ and the law outside $R$ unchanged. Every proper subset of the bits retains its joint law, since the last unobserved bit can always be chosen uniquely to enforce parity once all others are specified. Every set of at most $h$ schools omits at least one bit and therefore retains its entire original joint distribution.

### How the tree affects DA

On $R$ the only possible arcs for moved owners are the cover arcs and the chosen arcs from children to parents. A directed cycle cannot use a child-to-parent arc since those arcs strictly decrease distance to the root and cover arcs preserve it. Hence a stable matching trades some of the cover cycles in full and keeps the rest at home.

For a cycle $K$ to trade, each owner on it must prefer its successor's school to its own and every school on $K$ must have bit one. The only additional possible blocking students at its schools are the owners $v_L$ from its children. Each must prefer its actual assignment to $s_L$. If $K$ stays home, none of its schools can be blocked.

Determine the trades from leaves to root. Trade $K$ exactly when these conditions hold, using the already determined assignments of child owners. This gives a stable matching by the blocking tests just established. Moreover, whenever any stable matching trades $K$, this procedure also trades $K$. Inductively every child trading in that matching trades in the procedure. A child that trades only in the procedure strictly improves the assignment of its linking owner, which cannot create a new block at the parent. Thus the procedure trades a superset of the cycles in any stable matching and yields the student-optimal outcome, which is DA.

At any fixed profile, each cycle's trade indicator is either identically zero or a conjunction of bits in its subtree. Indeed it requires all its own bits. A child owner who prefers home to the parent school never blocks, since a trade can only help that owner. A child owner who prefers the parent school to home must trade to a school preferred to the parent school. This test is either impossible or exactly the child's trade indicator. The assertion follows inductively.

A conjunction on a proper subset of $S$ has unchanged probability. The conjunction on all of $S$ has conditional probability increased from $2^{-|S|}$ to $2^{1-|S|}$. Consequently each cycle trades with weakly greater probability, and the only possible change in any owner's assignment lottery is an increase in the probability of a preferred trade. This proves simultaneous weak improvement over all profiles.

For strict improvement choose every owner on a cover cycle to rank its successor's school first. For each nonroot cycle $L$ have $v_L$ rank $s_L$ second and home third. These schools are distinct. Complete all rankings arbitrarily. Every child must now trade for its parent to trade, so the root trades exactly on the full conjunction. Every root owner's first-choice probability increases by $\Pr(R)2^{-|S|}>0$. This proves Theorem 2.

For instance, let four schools have second tiers $\{2,x\}$, $\{1,3,x\}$, $\{4,x\}$, $\{3,x\}$ in order, with $x$ the sole outsider. The two directed cycles are the pairs $\{1,2\}$ and $\{3,4\}$, and the arc $3\to2$ links the second pair to the first. Thus all triples of school orders can retain their independent laws. With singleton tiers below each second tier there are $2\cdot6\cdot2\cdot2=48$ equally likely baseline draws. The construction increases each root owner's first-choice probability by $1/48$ at the profile specified above.

## 8. Relation to other lottery designs

[Abdulkadiroğlu, Pathak and Roth](https://doi.org/10.1257/aer.99.5.1954) and [Kesten and Kurino](https://www.sciencedirect.com/science/article/abs/pii/S089982561930082X) study strategy-proof improvements on deferred acceptance. Here the comparison is between probabilities before the tie-breaks are drawn. We do not improve on a given strict-priority outcome for every realization. For comparisons between common and independent lotteries using rank distributions, see [On rank dominance of tie-breaking rules](https://doi.org/10.3982/TE4762) and [Arnosti](https://nickarnosti.com/ResearchPapers/Arnosti_LotteryDesignForSchoolChoice.pdf). We require a weak gain for each individual at each cutoff and profile in the stated priority class.

[Ashlagi and Shi, *Improving Community Cohesion in School Choice via Correlated-Lottery Implementation*](https://web.mit.edu/iashlagi/www/papers/correlated-lottery.pdf) study correlation for community cohesion. [Aziz, Biró, Csáji and Demeulemeester, *Smart Lotteries in School Choice*, p. 3](https://arxiv.org/pdf/2602.10679v2#page=3), reference [6] of Csáji and Pejó, optimize an ex-post stable lottery after seeing preferences. Their [Example 2, p. 9](https://arxiv.org/pdf/2602.10679v2#page=9) explicitly explains how coordinating two lotteries helps at a given profile. Their [Theorem 7](https://arxiv.org/pdf/2602.10679v2#page=14) concerns constrained stochastic-dominance efficiency together with strategy-proofness and ex-post stability.

[Erdil, *Strategy-proof stochastic assignment*, Journal of Economic Theory 151 (2014), 146–162](https://doi.org/10.1016/j.jet.2013.11.002) already gives a strategy-proof ex-post stable improvement for randomized DA in a setting where students may report schools unacceptable. In that domain a strategy-proof, individually rational improvement over another such mechanism requires assigning more objects in expectation somewhere. See also the [working paper, Propositions 2 and 3](https://api.repository.cam.ac.uk/server/api/core/bitstreams/c34816aa-39b7-4fc8-886e-4db315d9242c/content#page=11). As in the [domain discussion of Csáji and Pejó, p. 27](https://arxiv.org/pdf/2612.20677v1#page=27), every school here is acceptable and truncations are unavailable as reports. The same students receive seats in every realization.

Here the priority coupling is fixed before reports, every school's full strict-order marginal is preserved, and the outcome at every draw is ordinary DA. The simultaneous gain concerns all variable cutoffs relative to independent tie-breaking. It does not imply that no further gain is possible. The ownership and outsider assumptions delimit the priority class in the characterization. For a mechanism defined on arbitrary priority profiles one can use this lottery within the class and leave independent tie-breaking unchanged elsewhere, because class membership depends only on priorities.
