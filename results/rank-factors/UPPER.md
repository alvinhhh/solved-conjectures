# Joining two proportional committees

[Question and bounds](README.md) · [Lower bound](PROOF.md) · [Arithmetic checks](budgets.py)

We use the definitions of [Dong and Peters, §§2 and 4](https://arxiv.org/pdf/2612.13647v1#page=3). Let $n\ge1$ be the number of voters, let $1\le k$ be the committee size, and set $q=n/k$. A voter approves their first $r$ candidates at rank $r$. An $\alpha$-rank-JR violation occurs when at least $\alpha q$ unrepresented voters approve the same candidate at one rank. For $\alpha$-rank-PJR+, if at least $\alpha\ell q$ voters approve a common candidate outside the committee at one rank, their combined approvals must contain at least $\ell$ winners. All levels $\ell=1,\ldots,k$ and all ranks are tested. Exact endpoints have $\alpha=1$. In both arguments a sufficient set of fewer than $k$ winners can be enlarged arbitrarily without creating a violation.

The key change to [Theorem 4.3](https://arxiv.org/pdf/2612.13647v1#page=13) is to reconfigure between two repairs by varying how many of their first additions are held fixed. If their paying voters overlap substantially, both prefixes can use the same repair. Otherwise their union leaves a smaller problem to solve recursively.

## Rank-JR at factor 31/12

**Theorem.** Every pair of rank-JR committees is connected by single swaps in $31/12$-rank-JR. The [lower bound](PROOF.md) therefore puts the optimum in $[59/29,31/12]$.

Write $q=n/k$, $d=19/12$, $L=\lceil dq\rceil$. Approval means membership in the top $r$, and unrepresented means no approved member. A demand is a group of $L$ voters approving a common candidate at a common rank. A set meets it if some voter in the group approves a member at that rank. Call a set good on a voter subset if it meets all demands there. Measure voter mass in units of $L$ voters, keeping $L$ fixed throughout.

On any voter subset, start empty and repeatedly add the common candidate of a failed demand of least rank, until good. Charge the demand's voters to the addition. Ranks never decrease and charged blocks are disjoint, since charged voters remain represented at every later rank. For a prefix of the run, before its last addition rank the prefix is already good at those ranks. From that rank onward it represents every voter charged to the prefix. This handles equal-rank ties. Give an empty prefix last rank 1.

### Comparing two lists

Throughout the comparison $T$ is a positive integer. Voter masses and upper bounds on them may be real. Say two sets can be joined at budget $T$ if there is a sequence between them meeting all required demands, with individual sizes at most $T-1$ and consecutive unions at most $T$. In the following comparison the required demands may be any subfamily supported on an active voter set $H$ of mass at most $m$ within an ambient set $M$ of mass at most $s$.

Use lists $A,B$ of lengths $a,b$ that meet the required demands when complete. Each addition has a recorded rank and a unit block of voters in $M$ approving it at that rank. Ranks are nondecreasing and blocks within each list are disjoint. Each prefix meets the required demands at ranks strictly before its last rank. Assume the first list's blocks lie in $H$. Write $S=\lfloor s\rfloor$ and suppose $S<T$. If $a+b\le T$, join directly. Each list has at most $S<T$ entries. Otherwise fix an integer $1\le R\le S$ and consider all prefix lengths $i+j=R$, $i\le a,j\le b$, with prefixes $P,Q$, charged voter sets $F,G$, and intersection mass $c$.

* **Shared repair.** A greedy list $Y$ on $H\setminus(F\cap G)$ has size at most $m-c$ because $F\subseteq H$. Each of $P\cup Y,Q\cup Y$ meets the required demands. Before its prefix's last rank the prefix suffices, and thereafter any unmet demand would avoid the intersection.
* **Joint prefixes.** A greedy list $X$ on $M\setminus(F\cup G)$ has size at most $s-R+c$. Then $P\cup Q\cup X$ suffices. Before the later prefix finishes, that prefix already suffices. From then on both charged sets are represented. Traverse pairs from $(\min(a,R),R-\min(a,R))$ to $(R-\min(b,R),\min(b,R))$, decreasing $i$ and increasing $j$ by one. Consecutive prefix unions use at most $R+1$ candidates, excluding repairs.

**Auxiliary comparison.** In this setting take $R=S$. If
$$
 2\lfloor s+m-T\rfloor-1\le T-S,
 \tag{A}
$$
the lists can be joined at budget $T$. Indeed, when $a+b>T$ we have $S+m-T-1\ge0$ since $a\le m,b\le S$. If some $c>S+m-T-1$, use
$A,P\cup Y,Q\cup Y,B$.
All consecutive unions have size at most $S+m-c<T+1$. Both prefixes are nonempty, so the individual intermediate sets save one seat. Otherwise each $X$ has size at most $\lfloor s+m-T\rfloor-1$. The consecutive union bound for joint prefixes is then at most $S+1+2(\lfloor s+m-T\rfloor-1)\le T$, with each individual set of size at most $T-1$. The first and last contain the respective endpoints.

### Main bridge

**Lemma.** If $s=m=T/d$, $H=M$, the two lists can be joined at budget $T$ for any integer $T\ge1$.

**Proof by induction.** Assume $a+b>T$, so $2S>T$. Choose $R=\lfloor 7T/12\rfloor$, except use $R=S$ at $T\in\{5,8,10,13,15,17\}$. We use
$$
 1\le R\le S,\qquad
 2(\lceil s\rceil-R)-1\le R+S-T,\qquad R+S-T\ge1.
 \tag{B}
$$
For $T\ge32$, the middle inequality follows from $3R\ge7T/4-11/4\ge T+s+1\ge T+2\lceil s\rceil-S-1$, and the others follow directly. For $T<32$ with $2S>T$, the values are $5,7,8,\ldots,31$. Here $R=S$ through 15 and at 17. For the rest $S-R=1$ except at $27,29$ where it is 2, with $R+S-T\ge3$ and at least 5 in those two exceptions. These verify (B).

**Large intersection.** If some $c>R+s-T-1$, use the shared repair. Both prefixes are nonempty by (B). The middle union has size at most $R+s-c<T+1$, so fits, and each intermediate set saves one seat. To join $A$ to $P\cup Y$, hold $P$ fixed. For the demands it does not meet, the active set may be reduced to $M\setminus F$. Indeed all these demands occur at or after its last rank and avoid $F$. Compare the tail of $A$ and the list $Y$ with parameters
$$
 T'=T-i,\qquad m'=s-i,\qquad s'=s-c,\qquad M'=M\setminus(F\cap G).
$$
The tail charges only active voters, and meets the residual demands with the prefix property because $P$ meets none of them. The greedy list $Y$ has the same property on this family since it runs on $M'$. It may contain members of $P$, which causes no problem when taking unions. Now $S'=\lfloor s'\rfloor\le T-R<T'$ and
$$
 s'+m'-T'=2s-T-c<s-R+1,\quad
 T'-S'\ge R-i=j\ge\lfloor R+s-T-1\rfloor+1=R+S-T.
$$
In particular $\lfloor s'+m'-T'\rfloor\le\lceil s\rceil-R$, so (B) implies (A) with these primed parameters. The auxiliary comparison followed by adjoining $P$ gives the desired join. Interchange the two lists for the other end.

**Small intersections throughout.** Otherwise every joint-prefix repair satisfies $|X|\le 2s-T-1$. At the first pair, if $a\le R$ the repaired set contains $A$. If $a>R$, the first pair is $(R,0)$ and the union with $A$ has size at most $2S-R\le T$, using (B) and $3S\le2T$. The last pair is symmetric.

At the six exceptional values of $T$, join adjacent pairs directly. In the displayed order of exceptions, $2\lfloor2s-T\rfloor-1$ equals $1,3,3,5,5,7$, respectively, each at most $T-R$. Thus the same consecutive and individual bounds as in the auxiliary comparison hold.

For all other values insert the shorter prefixes $(i-1,j)$ between $(i,j)$ and $(i-1,j+1)$, again with a greedy run on the complement of their charged union. Its electorate $E_0$ contains either neighboring repair electorate $E$, with at most one extra unit of voter mass. Thus
$$
 \operatorname{mass}(E_0)\le 2s-T\le (T-R)/d
$$
since $R\le(d-1)T$. For each such edge hold the larger pair of prefixes fixed. For the mass bound, the longer pair has charge intersection $c\le R+s-T-1$, so even the shorter pair covers mass at least $R-1-c$ and leaves at most $s-R+1+c\le 2s-T$. Apply induction with parameter $T-R$, ambient and active set $E_0$, required demands those supported on $E$, and greedy runs on $E_0,E$. The parameter is positive and smaller. Both lists satisfy the hypotheses, including the prefix property. Adjoin the larger prefixes, which use at most $R$ seats and ensure meeting the original demands whenever the demands on $E$ are met. At the shorter end drop the extra prefix candidate if present only for that edge. The shorter prefixes plus their repair suffice by the same rank argument and form a subset of the enlarged set. Reverse edges as necessary. Every pair lies on an edge since $a+b>T>R$. This proves the lemma. $\square$

**Shorter variant.** A bound of $(3+\sqrt5)/2$ follows without (A), (B), or any finite cases. Use $d=(1+\sqrt5)/2$ and $R=S$ throughout. If $c>S+s-T-1$, the shared repair joins the two lists directly as in the first case of the auxiliary comparison. Otherwise the recursion above applies since $S\le T/d=(d-1)T$. The same committee reduction works for both choices of $d$.

### Application to committees

From an exact endpoint $W$, assign each voter to their best member of $W$. Remove members in nondecreasing order of assigned counts. After $t$ removals let $R_t$ be the retained set and $U_t$ the voters assigned to removed members. Then $|U_t|\le tq$. For any set $D$ good on $U_t$, every committee containing $R_t\cup D$ satisfies $(1+d)$-rank-JR. Outside $U_t$ any voter unrepresented by $R_t$ was already unrepresented by $W$ at that rank, so fewer than $q$ such voters approve any common candidate. Inside $U_t$ the corresponding count is at most $L-1<dq$.

Take $D_t$ greedy on $U_t$ alone, using fixed tie breaking. For $t<k$ apply the lemma with $T=t+1$, $M=H=U_{t+1}$, required demands those supported on $U_t$, $A=D_t$, $B=D_{t+1}$. Indeed $|M|\le Tq\le (T/d)L$. Adjoin $R_t$ throughout. The resulting sets have size at most $k$ and consecutive unions of size at most $k+1$. At the end shrink $R_t$ to $R_{t+1}$, which is valid by goodness of $D_{t+1}$ on $U_{t+1}$.

Each such set has a connected family of size-$k$ completions by arbitrary changes to fillers. Two consecutive sets have a common completion if their union has size at most $k$. If it has size $k+1$, omitting one element exclusive to either side in turn gives adjacent completions. This joins the starting committee $W$ to the completions of $D_k$. Since $U_k$ is the whole electorate, both endpoints use the same $D_k$, completing the proof. $\square$

## Rank-PJR+ with a weighted argument

**Theorem.** Let $d>1$ solve $d(d-1)^2=1$, so $d\approx1.754878$. Exact rank-PJR+ committees are connected in $(1+d)$-rank-PJR+. The proof below uses its own $d$. Write $\delta=1/d$, $\lambda=1+\delta$, $\beta=1-\delta$.

### A weighted bridge

Use a candidate universe with voters and the original ranks. When restricting candidates, intersect each approval set with the remaining universe without renumbering ranks. A demand $(V,r,x,l)$ has $l\ge1$ integral, every voter in $V$ approves $x$ at rank $r$, and $Z$ denotes the union of their approvals there (restricted to the current candidate universe). A set meets the demand if it includes $x$ or contains at least $l$ members of $Z$. Suppose a nonnegative voter budget vector $f$ satisfies
$$
 f(V)>1+\lambda(l-1)
 \tag{1}
$$
for each demand in a given family. Fixing a set $K$ means deleting demands it meets, subtracting $|Z\cap K|$ from remaining requirements, and removing $K$ from the candidate universe. Thus any solution of the residual demands completes $K$.

A run has an initial set (possibly empty) and a list of distinct additions outside it in nondecreasing rank order. Each addition is paid one unit by voters who approve it at its recorded rank, with total payments per voter across that run at most $f$. The completed run meets all demands, and each prefix together with the initial set meets all demands at ranks strictly below its last addition rank (use 1 for the empty list). A run with empty initial set always exists by repairing a failed demand of least rank with its $x$. Earlier payments by $V$ went to approved candidates in $Z$, so at most $l-1$ units are spent by $V$ at failure. Inequality (1) leaves enough for the addition. Monotonicity gives the prefix property.

**Lemma.** Suppose $\sum f\le T/d$ for an integer $T\ge1$. For any two runs $A,B$ with initial sets $I,J$, put $u=|I|+|J|$. Their completed sets are joined by sets meeting the demands, each of size at most $T+u-1$, with consecutive unions of size at most $T+u$.

**Proof.** Induct on $T$. Put $s=T/d$, $S=\lfloor s\rfloor$. The list lengths $a,b$ are at most $S<T$. If $a+b\le T$, use the endpoints directly. Otherwise $2S\ge T+1$. For prefixes of the two lists with $i+j=S$, write $P,Q$ for the sets of additions, $p,q'$ for their voter payment vectors, and $c=\sum_v\min(p_v,q'_v)$.

**Large intersection.** If $\delta c>S+s-T-1$ at any such pair, reserve $z=\delta\min(p,q')$ coordinatewise. Build one common list $Y$ starting empty, repairing a least-rank failure of either $I\cup P\cup Y$ or $J\cup Q\cup Y$, from budget $f-z$. For a failing demand on the first side, its rank is at least the last prefix rank on that side. Thus $z(V)\le\delta |P\cap Z|$. Earlier payments in $Y$ by $V$ total at most $|Y\cap Z|$. Even when $P,Y$ overlap the sum is at most $\lambda(l-1)$ since the demand fails. The other side is identical. Hence (1) funds each step, and $|Y|\le s-\delta c$. Use these two enlarged prefixes between the endpoints. Consecutive unions have size at most $u+S+|Y|<u+T+1$, and each enlarged prefix saves at least one seat since $c>0$ implies both prefixes are nonempty.

**Small intersections throughout.** Otherwise $c\le d(S+s-T-1)$ on the whole line. Traverse the prefix pairs from $(a,S-a)$ to $(S-b,b)$, inserting $(i-1,j)$ between consecutive $(i,j),(i-1,j+1)$. At every pair, including inserted ones, fix
$$
 K=I\cup J\cup P\cup Q.
$$
Define a reserved vector $z_K$ for this pair as follows. For each candidate in both lists' prefixes multiply both its payment columns by $\lambda/2$. Leave all other columns unchanged. Sum the resulting columns separately for each list, and take the coordinatewise maximum of the two sums. This is at most $f$. For any demand not met by $K$, the rank is at least both last prefix ranks. Thus all reserved amounts from $V$ come from candidates in $K\cap Z$, with at most $\lambda$ per candidate even for duplicates. Consequently $f-z_K$ satisfies (1) for the residual demands. Choose a greedy run $X_K$ from that residual budget and use $K\cup X_K$. These choices are indexed by prefix pairs even if two fixed sets coincide. The first and last sets contain the respective endpoints. A smaller pair is contained in each neighboring larger pair at the level of fixed candidates, regardless of the greedy repairs.

For one edge let $K_0\subseteq K_1$ correspond to the shorter and longer pairs. Write $h=|P\cap Q|$ and $c$ for the longer pair's duplicate count and payment intersection. Put
$$
 g=f-\min(z_{K_0},z_{K_1}).
$$
It dominates both residual budgets coordinatewise. It satisfies (1) for the demands after fixing $K_0$. We claim
$$
 \sum g\le s-(S-1)+c+\beta h.
 \tag{2}
$$
Indeed, take the shorter pair's original columns but scale them by the longer pair's multipliers. The resulting maximum of the two list totals, coordinatewise, is bounded above by both reserved vectors, since multipliers only decrease upon extension. Before scaling, the shorter pair's maximum has total at least $S-1-c$, as its intersection cannot exceed the longer pair's. Scaling loses at most $2-\lambda=\beta$ per longer-pair duplicate, proving (2).

Now
$$
 \sum g\le s-S+1+d(S+s-T-1)+\beta h
 \le d(2s-T)+\beta h
 \le (T-S+h)/d .
$$
The middle inequality uses $S\le s$, $d>1$. The last uses $d^2(2-d)=d-1$, so $d(2s-T)=(T-s)/d$, and $\beta\le1/d$ since $d<2$. Apply induction on the demands after fixing $K_0$ with budget $g$ and parameter $T'=T-S+h$, positive and smaller since $h\le S/2$. Its first run is $X_{K_0}$ with empty initial set. Its second is $X_{K_1}$ with initial set $K_1\setminus K_0$. This is a valid run since fixing that initial set gives precisely the longer pair's residual demands. Both payment vectors fit $g$. Adjoin $K_0$ throughout. The resulting union bound is
$$
 T'+|K_1\setminus K_0|+|K_0|=T'+|K_1|\le T+u,
$$
and individual sets save one seat. Every pair lies on an edge because $a+b>T>S$. The first and last containments therefore also fit. This proves the lemma. $\square$

### Rank-PJR+ application

Normalize voter mass to $1/q$ per voter, total $k$. From an exact endpoint $W$, allocate voter mass to its members with cap $d$ each, processing ranks in increasing order and spending as much as possible on approved members before advancing, as in Theorem 4.3. All mass is spent by the end since $d>1$. Let $Q_*$ be the full members. Retain these and remove the others in nondecreasing received mass. After $t$ removals write $R_t$ for retained members, $f_t$ for each voter's mass spent on removed members divided by $d$. Then $\sum f_t\le t/d$, since the removed members have the smallest receipts among all of $W$, whose average is 1. The vectors are nested coordinatewise.

Form all demands for $(1+d)$-rank-PJR+, namely candidate $x$ common to the group at a fixed rank, voter mass at least $(1+d)\ell$, and requirement $\ell$. Fix $R_t$. For any remaining demand let $b$ count approved retained members, so $l=\ell-b$. Voters in $V$ not fully spent by its rank have approved only full members of $W$ there. Their mass is less than $b+1$ by exact rank-PJR+ on $W$ at level $b+1$ if $x\notin W$, since their collective approved members of $W$ lie among those $b$. If $x\in W$, then $x$ was removed and never full, so there are no such voters. Fully spent voters in $V$ paid at most $db$ to retained members. Hence
$$
 f_t(V)>\big((1+d)\ell-(b+1)-db\big)/d
 =1+\lambda(l-1).
$$
This also handles a fractional quota $q$ since it is the voter mass that is divided. Take a greedy run $D_t$ on these residual demands with budget $f_t$. For successive stages use the lemma on the demands after fixing $R_{t+1}$, with $T=t+1$, budget $f_{t+1}$, initial sets $R_t\setminus R_{t+1}$ and $\varnothing$, and lists $D_t,D_{t+1}$. Here $u=1$. Adjoining $R_{t+1}$ gives individual sizes at most $k$ and unions at most $k+1$. The completion argument above applies. At $t=0$ the initial committee is valid. At $t=1$ the entire released budget is at most $1/d<1$, whereas any residual demand would require more than one by (1). The first removal therefore needs no repair.

At the last stage $Q_*\cup D_{k-|Q_*|}$ has size at most $k/d$, as all its members cost $d$ from disjoint budget allocations. A common set of size at most $k/(1+d)$ meeting all approximate demands is obtained greedily from scratch, charging $1+d$ mass per least-rank repair. A failing group spent at most $(1+d)(\ell-1)$ on earlier repairs, so this is feasible. Since $1/d+1/(1+d)\le1$, each endpoint's final set joins that common set by the same completion argument. $\square$
