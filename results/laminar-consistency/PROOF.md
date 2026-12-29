# Two decompositions of one electorate

[Question and verification](README.md) · [Lean statements](../../lean/LaminarConsistency.lean) · [Exact check](verify.py)

## Theorem

No consistent approval-based committee rule satisfies laminar proportionality in the positive-seat sense of [Peters and Skowron, Definitions 2 and 3](https://dominik-peters.de/publications/laminar.pdf#page=10). Already 66 candidates and 65 seats suffice. The rule may depend on candidate and voter identities and may return ties.

This answers the [question after Theorem 8](https://arxiv.org/pdf/2612.37812v1#page=16) of Papasotiropoulos and Schierreich. Their impossibility proof uses the version allowing zero-seat subproblems. Here every recursive part has a positive number of seats.

## Conventions

We use profiles indexed by finite sets of voters as in [Definition 1](https://arxiv.org/pdf/2612.37812v1#page=3). Adding profiles combines disjoint electorates. In particular a decomposition can use any partition of the voters, as in the proof of Theorem 8. The argument also applies to ballot multisets.

Each profile has a nonempty set of winning committees. Consistency says that if two elections have a winner in common, the winners of their sum are exactly the intersection. Inductively this holds for any finite nonempty family with a common winner. All calls to consistency use the same 65 seats.

For the laminar axiom we use these recursive operations.

* A unanimous group approving a set of size at least its seat count may choose that many members of the set.
* Parts with disjoint approved candidate sets and equal voter-to-seat ratios may be joined. Their committees are united.
* Above a nonunanimous part we may put a fresh candidate on every ballot and add one seat. This candidate must be elected. A set of candidates placed above a part repeats this operation.

Every winning committee on such a profile must be laminar proportional. In particular it contains only approved candidates. Each leaf below has at least one seat. An individual candidate used as a leaf has one seat. A set written above a part contributes its cardinality in seats.

## Five pairs of elections

Partition the candidate set $C$ into $U,V,X,Y,D,F$ of sizes $16,16,2,2,19,11$, respectively. Write $D=\{d_1,\ldots,d_{19}\}$. Denote the committee omitting only $c$ by $W_c$. Juxtaposition in a ballot denotes union, with a single candidate standing for its singleton.

Use rational voter masses as shorthand. Multiply the displayed masses by $M=35\cdot935$ everywhere, including the weights specified below, **before** applying the rule. Thus the rule will only be evaluated on unweighted finite elections.

For $1\le i\le5$, form $Q_i$ as follows.

| Part | Ballots and masses | Seats |
| --- | --- | ---: |
| $U$ above $X$ with one seat and $d_i$ with one seat | $UX$ and $Ud_i$, each $9$ | 18 |
| $V$ above $Y$ with two seats and the 18 other members of $D$ separately | $VY$ of mass $18/5$ and $Vd$ of mass $9/5$ each for $d\ne d_i$ | 36 |
| $F$ as 11 separate parties | $\{f\}$ of mass $1$ for each $f\in F$ | 11 |

Each top-level part has one mass unit per seat. Below $U$ and $V$ the respective ratios are $9$ and $9/5$. The only choice is which member of $X$ to omit. Indeed at the top, disjoint splits cannot separate any two overlapping ballots, so they can only group whole connected components of the ballot intersection graph. Their seat counts are fixed by their masses. In either nonsingleton component the common candidates must be removed before any split is possible. The remaining disjoint unanimous groups then have their indicated seat counts. This accounts for every possible recursion.

Form $\bar Q_i$ by interchanging $U,V$ and $X,Y$ as blocks. Its only choice is which member of $Y$ to omit. We will use both profiles on **fixed labels**, with the placement described below.

Choose one winning committee on each of the ten profiles. The omitted pair for index $i$ lies in $X\times Y$, a four-element set. Two indices $i\ne j$ therefore have the same pair, say $(x,y)$. Write $X=\{x,x'\}$ and $Y=\{y,y'\}$. Let $\sigma$ exchange $U$ and $V$ by any fixed bijection and its inverse, exchange $x$ with $y$ and $x'$ with $y'$, and fix $D\cup F$. The ballot counts of $\bar Q_h$ are those of $\sigma Q_h$ regardless of these choices. We make no assumption about how the rule responds to renaming.

## Auxiliary elections

Put $S=\{d_i,d_j\}$ and $G=D\setminus S$, so $|G|=17$. Use a fixed cyclic order on each of $F,G$. Make the following choices.

1. Take four consecutive members $L$ of $F$, with any of 11 starting points.
2. Take twelve consecutive members $K$ of $G$, with any of 17 starting points. Let $g$ be the next member.
3. Choose the two-element set $J$ from the five entries of this list, counting repeats separately
   $$
   S,\quad S,\quad S,\quad\{d_i,g\},\quad\{d_j,g\}.
   $$

Each of the $935=11\cdot17\cdot5$ choices gives a profile with the following parts.

| Top part | Groups immediately below | Seats |
| --- | --- | ---: |
| $V$ | $y'$ above the five separate leaves in $\{y\}\cup L$, and two separate leaves in $J$ | $16+6+2=24$ |
| $U$ | $x'$ above the seven separate leaves in $F\setminus L$, and twelve separate leaves in $K$ | $16+8+12=36$ |
| Singletons | Each member of $D\setminus(J\cup K)$ separately | 5 |

Use one unit per seat at the top. Below $V$ there are $24/8=3$ units per seat, giving $3$ per outer leaf and $18/5$ per leaf under $y'$. Below $U$ there are $36/20=9/5$ units per seat, giving $9/5$ per outer leaf and $72/35$ per leaf under $x'$. Each singleton has one unit. These ratios certify all the splits. Every common-candidate addition is above a split with at least two distinct ballots.

Give each profile weight $3/935$, so the actual multiplier for its ballots is $3M/935=105$. This makes every count integral. The approved set is exactly $C\setminus\{x\}$. Since there are 65 seats, the unique winner is $W_x$, for every placement of voter labels. The corresponding profiles with candidates permuted by $\sigma$ similarly force $W_y$.

## Balance of the two sums

Add $Q_i,Q_j$ and all the weighted auxiliary elections to obtain $T$. The auxiliary contribution is three times the uniform average. In each row the two entries below are masses **per indicated ballot**, before multiplication by $M$.

| Ballot on the $U$ side | Mass | Corresponding ballot on the $V$ side | Mass |
| --- | ---: | --- | ---: |
| $UX$ | $2\cdot9=18$ | $VY$ | $2(18/5)+3(18/5)=18$ |
| $Ud$ for $d\in S$ | $9$ | $Vd$ | $9/5+3(4/5)3=9$ |
| $Ud$ for $d\in G$ | $3(12/17)(9/5)=324/85$ | $Vd$ | $2(9/5)+3(2/5)(1/17)3=324/85$ |
| $Ux'f$ for $f\in F$ | $3(7/11)(72/35)=216/55$ | $Vy'f$ | $3(4/11)(18/5)=216/55$ |

All remaining ballots are singletons fixed by $\sigma$. Thus the two decompositions, the second using $\bar Q_i,\bar Q_j$ and the permuted auxiliaries, have identical ballot counts.

## Fixing voter labels before choosing the pair

We now specify the ten initial profiles on actual voters. Use separate supplies of labels for distinct ballots. Within either family the five electorates must be pairwise disjoint. Across the two families we can share labels of identical ballots. All sizes below are multiplied by $M$.

* For $UX$, give the five $Q_h$ disjoint groups of size $9$ each. For $\bar Q_h$ take a subgroup of size $18/5$ of the corresponding group. For $VY$ reverse the roles.
* For $Ud_h$ with $h\le5$, give $Q_h$ a group of size $9$. Inside it put four disjoint groups of size $9/5$ for $\bar Q_\ell$ with $\ell\ne h$. For $h>5$, only the barred family uses $Ud_h$, with five disjoint groups of size $9/5$. For $Vd_h$ reverse the roles.
* For each singleton $\{f\}$, use five disjoint groups of size $1$, sharing the group for index $h$ between $Q_h$ and $\bar Q_h$.

These prescriptions are independent of the winning choices. For the selected pair, take the union of the labels already used by $Q_i,Q_j,\bar Q_i,\bar Q_j$ on each ballot. For $UX,VY$ this uses $18$ units each. For each side of $S$ it uses $9$, since the smaller group is inside the larger one. For each side of $G$ it uses $18/5\le324/85$. Each singleton in $F$ uses two units. Thus every union fits into the corresponding count of $T$.

Add fresh labels to fill the counts of $T$. In each decomposition separately, after reserving its two specified electorates, the remaining labels of each ballot can be partitioned according to the required auxiliary counts. Both decompositions now give literally the same labelled election.

In the first decomposition every profile has $W_x$ among its winners, and the auxiliaries have no other winner. By consistency $T$ has unique winner $W_x$. The second decomposition likewise makes $W_y$ its unique winner. Since $x\in X$ and $y\in Y$ are different, this is impossible.
