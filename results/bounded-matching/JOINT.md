# The value of knowing the matching size with three appearances per label

[Two-choice matching](DUEL.md) · [Bounded degrees](README.md) · [Exact checks](joint_check.py)

An online matcher sees at most two possible neighbors per arrival. If each neighbor can appear at most three times, the best opening decision can depend on the size of a maximum matching. The conflict already arises after two offers shared by inputs of different sizes. We determine the exact cost of withholding that size, both in matches and in competitive ratio.

## Model and results

Fix a finite set $V$ of offline labels and a horizon $m$. Each arriving row reveals a subset of $V$ of size at most two. The algorithm may match the row irrevocably to one currently free label in it, or skip. Each match has value one. Every label occurs in at most $K$ rows. The algorithm knows $V,m,K$, and need not know a label's eventual number of appearances. Arbitrarily correlated private randomness is allowed. The adversary knows the policy and fixes the entire input independently of its realized random choices.

Write $n$ for the maximum matching size. We compare all feasible positive sizes $n\le\min(m,|V|)$. A policy's loss on an input is $n$ minus its expected number of matches. For each $n$, take the worst such loss over the inputs of that size.

**Theorem 1 (size announced).** Let $F_K(n)$ be the optimal worst loss if the policy is told $n$. The sharp competitive ratio is $1-F_K(n)/n$. For $K=1$ the loss is zero, and for $K=2$ it is $\lfloor n/2\rfloor/2$. For $K=3$ write $n=4h+r$, $0\le r<4$. Then
$$
 F_3(n)=\frac{9h}{8}+
 \begin{cases}
 0 & r=0\ \text{or}\ n=1,\\
 9/56 & r=1,\ h\ge1,\\
 1/2 & r=2,\\
 3/4 & r=3.
 \end{cases}
$$
These values already hold on perfect instances with $n$ rows and $n$ labels. Extra labels and empty rows suffice to place the obstructions in any larger fixed universe and horizon.

At $n=5$ the answer is $9/7$ lost matches, giving ratio $26/35$. On the fixed five rows
$$
 \{a,b\},\ \{b,c\},\ \{d,e\},\ \{c,e\},\ \{e\},
$$
the usual Half-Half rule loses $21/16$. Indeed the probabilities of never matching $a,b,d,c,e$ are $1/2,1/4,1/2,1/16,0$. At the fourth row the two vacancies come from disjoint sets of coin tosses and have probabilities $1/4,1/2$. No label appears more than three times.

**Theorem 2 (size hidden).** Fix $K=3$ and $m,|V|\ge5$. For a single policy used at all sizes, let $E_n$ be its worst loss at size $n$ minus $F_3(n)$. The Pareto frontier of these excesses is the following segment, parametrized by $0\le t\le1$. Use nonnegative integers $h,j$ in the subscripts.
$$
 E_{4h+3}=\frac{t}{28},\qquad E_{4j+5}=\frac{3(1-t)}{112},\qquad E_n=0\ \text{otherwise}.
$$
Only in-range coordinates are included. Every point is realized, and a proposed vector of simultaneous **upper bounds** is feasible exactly when it lies coordinatewise above some point of the segment. In particular
$$
 \min_{\text{policy}}\max_n E_n=\frac{3}{196},
 \qquad
 \min_{\text{policy}}\max_n\frac{E_n}{n}=\frac{3}{812}.
$$
The second objective measures the difference between the informed optimal ratio at each size and the policy's worst ratio there. For $K\le2$, a single policy attains the informed optimum at all sizes.

The two claims about information concern the **profile at each size**. The single bit indicating $n\in\{5,9,13,\ldots\}$ suffices to attain the entire informed profile. When $m,|V|\ge5$, the best one ratio across all sizes is $23/32$ with or without the bit. Indeed the four-label case forces that upper bound, and the policy at $t=0$ loses at most $9n/32$ in every residue class.

## Earlier results

[Bhangale, Chakraborty and Harsha, ISAAC 2025, §§4.1–4.2](https://drops.dagstuhl.de/storage/00lipics/lipics-vol359-isaac2025/html/LIPIcs.ISAAC.2025.13/LIPIcs.ISAAC.2025.13.html) establish optimality of the folklore Half-Half rule for unrestricted two-choice matching and use a binary tournament as the obstruction. [Xu, §6.3, equation (73)](https://arxiv.org/html/2610.17545v1#S6.SS3) analyzes the finite layered example for Ranking. The [separate size and degree guarantees](DUEL.md) use the same Half-Half policy. Here the restrictions hold simultaneously, and knowing the exact matching size has a positive value.

[Dürr, Konrad and Renault](https://drops.dagstuhl.de/storage/00lipics/lipics-vol057-esa2016/LIPIcs.ESA.2016.37/LIPIcs.ESA.2016.37.pdf) study oracle advice and randomization in online bipartite matching. [Jin and Ma](https://arxiv.org/abs/2206.11397) give an exact tradeoff between robustness and consistency for a two-stage model with a suggested matching. They also discuss initial randomization between policies. Our coordinates compare a single sequential policy with the separate minimax guarantees under each promise on the matching size. Rows with zero or one neighbor are allowed throughout. Knowing the cap provides no list of actual offline degrees.

## Two policies

For $K=1$ take any free label. Every nonempty row can be matched. For $K=2,3$ always match when possible. If both labels are free, give priority to a label on its last **permitted** appearance, as determined by the count including this row. Break equal priorities with fresh fair coins, with one exception specified below.

Before a row, classify each label using the previously seen rows, counting every appearance even on skipped rows.

* $A$ has never appeared.
* $C$ has appeared once, and its partner on that row had already appeared exactly once before that row.
* $P$ has appeared once in any other way, including in a singleton.
* $T$ has appeared at least twice.

Policy $O$ uses the fair tie rule above. Policy $B$, for $K=3$, changes only a free $A,P$ tie. It takes $P$ with probability $4/7$ and $A$ with probability $3/7$. Each policy uses independent coins. The policy for a point $t$ in Theorem 2 selects $B$ with probability $t$ and $O$ otherwise **once**, before the first arrival.

### Joint vacancy bound

For each policy separately, assign weights $w_A=1$, $w_P=w_T=1/2$. For $K=3$ use $w_C=1/4$ under $O$ and $2/7$ under $B$. For $K=2$ use $w_C=1/2$. For any set $R$ after any prefix,
$$
 \Pr(R\text{ is entirely free})\le\prod_{i\in R}w_i .
$$
Induct on the prefix. A row missing $R$ changes neither side. A singleton touching $R$ or a pair inside it makes the left side zero. If just $i$ of a pair $\{i,j\}$ lies in $R$, the new event requires that all of $R\cup\{j\}$ were free and the tie favored $j$. This uses the fixed tie probability for those types. It suffices that this probability times $w_i w_j$ fits the new weight of $i$.

For an already seen $i$ even the full product is at most $1/2$. For a new $i$ paired with a new label the coin is fair. If the partner is on its last permitted appearance, its weight is at most $1/2$ and the new type of $i$ has weight $1/2$. The remaining case is a new label facing a once-seen partner at cap three. The product times the leave-free probability is at most $1/4$ under $O$ and $2/7$ under $B$, as required for type $C$.

### Charging a fixed comparison

Fix a comparison matching of size $n$. After a prefix let $S$ be the labels used strictly later by that matching, and $q_i$ the probability that $i$ is still free. Define
$$
 D=n-|S|-\sum_{i\in V\setminus S}(1-q_i).
$$
Initially $D=0$ and finally it is the loss against this comparison. A comparison skip cannot increase $D$. When the comparison uses $i$, its new vacancy is charged, less any increase in occupancy outside the old $S$. A singleton has zero charge. If a pair's other label $j$ is outside the old $S$, the change is the old joint vacancy minus the old $q_j$, hence nonpositive. This follows since the two new vacancies sum to the old joint vacancy.

It remains to pay for a pair of labels both in the old $S$ when the comparison uses one, say $i$, and retains the other. Call this a merge. The retained label must have another permitted appearance. Thus if $i$ is on its last permitted appearance, it is taken whenever free and the charge is zero. In all other cases the charge is bounded by the old weight product times the probability of leaving $i$ free in a tie.

Let $a,b,c$ count types $A,P,C$ in $S$ respectively. We will keep $D+H(a,b,c)$ nonincreasing. A label of type $T$ carries no potential. At cap two take $H=\lfloor a/2\rfloor/2$. The only merge with potentially positive charge is $A,A$, costing $1/2$ and removing two fresh labels. Other changes cannot increase $a$. This proves the claimed cap-two guarantee.

### Cap-three potentials

Put $f=\lfloor a/2\rfloor$, $e=a\bmod 2$, $u=f+b$, $v=u\bmod 2$. The potentials are
$$
\begin{aligned}
 16H_O &=8f+2\lfloor u/2\rfloor+\lfloor(c+v)/2\rfloor+e(3+v),\\
 56H_B &=28f+9e+7\left\lfloor\frac{\lceil a/2\rceil+b}{2}\right\rfloor+4c.
\end{aligned}
$$
First consider any appearance that only advances a type, or removes one label. For $O$, at fixed $e$ the part after $8f$ is nondecreasing in $u,c$. A unit increase in $u$ adds at most two, and a unit increase in $c$ adds at most one. Indeed on the change $v=0\to1$ the increment in $u$ contributes $e$ plus zero or one, and on $v=1\to0$ it contributes two minus these terms. Removing an $A$ gains at least three units for odd $a$ and at least $8-4=4$ for even $a$. This pays for replacing it by a $P$ or $C$ if it stays. For $B$ removing an $A$ gains at least nine or nineteen units respectively, also enough to add a $P$ or $C$. Removing $P,C$ or changing either to $T$ cannot increase either potential. This handles all steps without a positive charge.

For the remaining merges let $d=w_C$. The maximum charges, in matches, follow directly from the joint vacancy bound.

| Types | $O$ | $B$ |
|---|---:|---:|
| $AA$ | $1/2$ | $1/2$ |
| $PP$ | $1/8$ | $1/8$ |
| $PC$ | $d/4$ | $d/4$ |
| $CC$ | $d^2/2$ | $d^2/2$ |
| $AC$ | $d/2$ | $d/2$ |
| $AP$, retain $P$ | $1/4$ | $2/7$ |
| $AP$, retain $A$ | $1/4$ | $3/14$ |

The retained label's type is given **before** this row. A retained $A$ becomes $P$ after $AA$, or $C$ after $AC,AP$. A retained $P$ or $C$ becomes $T$.

* For $O$, use sixteenths. The drops for $AA,PP,CC$ are $8,2,1$. For $PC$ both $u,c$ decrease by one, giving $2-e$ for even $u$ and $1+e$ for odd $u$. For $AC$ the drop is at least three since the final count of $C$ cannot increase. For $AP$ remove one $A$ and one $P$, then add at most one $C$. If $a$ is odd and $u$ even, removing the $A$ gains three. Changing $(u,c)$ to $(u-1,c+1)$ after $e$ becomes zero gains one more. If both are odd the gain from removing $A$ alone is four, and changing $(u,c)$ to $(u-1,c+1)$ leaves the remaining terms unchanged. For even $a$ the drop in $u$ is two, giving at least $8+2-4-1=5$ units.
* For $B$, use fifty-sixths. The drops for $AA,PP,CC$ are $28,7,8$. For $PC$ the drop is at least four and for $AC$ at least nine. For $AP$ removing the two old labels gains $9+7=16$ for odd $a$, since $\lceil a/2\rceil+b$ decreases by two. For even $a$ it gains at least nineteen. Only the last row of the table can cost another four units of potential, leaving at least twelve for its charge.

Thus every merge is covered. Any remaining change to labels in $S$ can only decrease the potential. At the end $S$ is empty, so loss is bounded by the initial potential. Substituting $(a,b,c)=(n,0,0)$ for $n\ge2$ gives
$$
 H_O=F_3(n)+\frac{3}{112}\mathbf 1_{\{n\equiv1\bmod4\}},\qquad
 H_B=F_3(n)+\frac1{28}\mathbf 1_{\{n\equiv3\bmod4\}}.
$$
At $n=1$ the first nonempty offer gives a match under either policy. Choosing $B$ for $n\equiv1\bmod4$ and $O$ otherwise proves the upper bound on informed loss.

## Obstructions on fixed inputs

We describe a row and then **retire** one of its labels, meaning that it never appears again. Matching each row to its retiring label gives the promised perfect comparison on the active labels. We select the next row using only the policy and the fixed prefix. In particular every vacancy below is an unconditional probability for that prefix. The resulting entire input can be determined before play, even when the policy remembers every past decision or sometimes skips.

If a pair is jointly free with probability $p$ before its row, the two vacancies after the row sum to at least $p$. Retire the more likely vacant label and offer the other as a final singleton. This costs the policy at least $p/2$ in loss. Applied to disjoint fresh pairs, with a singleton if necessary, it proves the lower bound for $K=2$.

For $K=3$, suppose $c$ has appeared at most once and has vacancy $y$. Offer two fresh labels $d,e$, retire one, then use the preceding pair construction on the survivor and $c$. Write $q_d,q_e$ for the vacancies after the fresh pair, and $p_{cd},p_{ce}$ for the respective joint vacancies then. The two choices force at least
$$
 q_d+p_{ce}/2 \quad\text{or}\quad q_e+p_{cd}/2.
$$
Here $q_d+q_e\ge1$ and $p_{cd}+p_{ce}\ge y$, since at least one of $d,e$ stays free whenever $c$ is free. The better orientation forces at least $1/2+y/4$. This gives $3/4$ on three fresh labels. On four, start with a fresh pair and retire the endpoint with vacancy $\alpha\ge\beta$ where $\beta$ is the other vacancy. Then run the three-label construction with the survivor and two fresh labels. The loss is at least $\alpha+1/2+\beta/4\ge9/8$ by $\alpha+\beta\ge1$.

### Five labels and the forced bias

Start with $\{a,b\}$, naming the endpoint with larger vacancy $a$. Retire $a$ and offer $\{b,c\}$ with $c$ fresh. Write $x,y$ for the new vacancies of $b,c$. We have $x+y\ge\beta$. Consider two continuations.

1. Retire $c$, finish $b$ as a singleton and use a fresh two-label construction. Loss is at least $W=\alpha+y+1/2$.
2. Retire $b$ and use the three-label construction from $c$ with two fresh labels. Loss is at least $Z=\alpha+x+1/2+y/4$.

In each case all five rows satisfy the cap. Consequently
$$
 \max(W,Z)\ge(3W+4Z)/7
 =\alpha+1/2+4(x+y)/7
 \ge\alpha+1/2+4\beta/7\ge9/7.
$$
For $4j+5$ labels append $j$ fresh four-label blocks. The four-label argument applies to the unconditional policy law after every fixed prefix, and none of the previous retired labels can be matched again. Losses therefore add without any independence assumption. Together with the two-, three- and four-label constructions and a singleton, this gives the lower bound in every residue class. Pad with empty rows to the prescribed horizon. This proves Theorem 1.

For any optimal informed policy at size $4j+5$, all inequalities in the five-label calculation must be equalities, including $W=Z$. They force
$$
 \alpha=\beta=1/2,\qquad x=3/14,\qquad y=2/7.
$$
In particular either endpoint may serve as the returning label. Both labels on row two are free with probability $1/2$. The vacancy of $b$ decreases by $1/2-3/14=2/7$, so the policy must take $b$ with conditional probability $4/7$ when both are free. This is a constraint on these opening rows, with no uniqueness assertion for the rest of the policy.

## Why hiding the size costs matches

Take any single policy on the fixed universe and horizon. Reuse the same first two rows $\{a,b\},\{b,c\}$ and probabilities $\alpha,\beta,x,y$ as above. If we retire $c$ and finish with $b$ alone, we have a three-label input with loss at least $U=\alpha+y$. The second five-label continuation still forces $Z=\alpha+x+1/2+y/4$. The policy cannot condition its first two choices on which continuation will be used. Thus
$$
 \frac34 U+Z=\frac74\alpha+x+y+\frac12
 \ge\frac74\alpha+\beta+\frac12\ge\frac{15}{8}.
$$
Append $h$ fresh four-label blocks on the first input and $j$ on the second, padding each with empty rows as needed. This can be done separately in the same universe for any two in-range sizes $4h+3$ and $4j+5$. The blocks cancel against their informed losses. Since $15/8-(3/4)(3/4)-9/7=3/112$, we obtain
$$
 \frac34 E_{4h+3}+E_{4j+5}\ge\frac{3}{112}. \tag{1}
$$

Conversely mix $O$ and $B$ once as specified above. On every fixed input, expected loss is the corresponding mixture of the two losses. The two potential bounds therefore give the simultaneous upper bounds in Theorem 2. Each pair saturates (1), so every coordinate in either class is tight. Both classes are nonempty. All remaining coordinates have zero excess by Theorem 1.

For any feasible vector of upper bounds, all coordinates are nonnegative. Let $p$ and $q$ be their minima in the classes $4h+3$ and $4j+5$. Taking their minimizing indices in (1) shows that $3p/4+q\ge3/112$. Then $t=\min(1,28p)$ gives a point of the segment at most as large as the proposed bounds in every coordinate. Distinct points on the segment trade off strictly between the two classes. This proves the frontier assertion.

For excess matches, balance $t/28$ against $3(1-t)/112$. The optimum uses $t=3/7$ and costs $3/196$. For ratio regret the largest normalized costs on this segment occur at sizes three and five. Balancing $t/84$ against $3(1-t)/560$ gives $t=9/29$ and cost $3/812$, proving Theorem 2.

## Verification

The Lean statements in `DegreeGap.Joint` use a finite label set and histories stored with the newest row first. A randomized policy has a law on occupied sets at each revealed history, with successive laws coupled by legal online moves. Any policy with private memory induces those laws. Conversely one may condition each coupling on its previous occupied set, choosing any legal move in zero-mass states. This gives an online implementation with the same marginals for every input. The policy mixture is at the level of laws and couplings. The joint vacancy inequality is used separately for each constituent.

* `exact_one`, `exact_two`, `exact_three` and `five_ratio` give greatest achievable ratios at each announced size.
* `forced_marginals`, `forced_coin` and `half_fails` describe the necessary opening choices and their consequence for Half-Half.
* `frontier_iff` characterizes simultaneous upper bounds for a single policy. `regret_loss` and `regret_ratio` give the two attained minima.

The finite [Python check](joint_check.py) uses exact rational arithmetic. Run `python3 -B joint_check.py` in this directory. It enumerates local potential transitions, small histories and comparison matchings, then solves finite hidden-input problems by dynamic programming on revealed rows and occupied sets. A separate five-label distribution has causal optimum $26/7$ matches.

For the hidden-size test, choose the returning endpoint uniformly in the opening pair. Use the short continuation with probability $3/7$, otherwise the long one with fair choices of survivor at the two later pairs. Pad to five rows. On these ten inputs the optimum without size information is $43/14$ matches. The weighted **worst-case guarantees** from Theorem 1 average to $605/196$, a difference of $3/196$. The ratio test weights the two sizes by $9/29$ and $20/29$ before dividing payoffs by their respective sizes. This rescales the same difference by $7/29$.

Revealing the size to a policy optimized for this particular distribution gives $5/2$ and $31/8$ matches on the short and long subproblems, averaging $23/7$ with the original weights. This separate calculation illustrates why Theorem 2 specifies the worst-case benchmark. The finite checks are independent illustrations of the general argument.
