# Pure equilibrium in unit-cost project submission games

[Question and scope](README.md) · [Party-list elections](PROOF.md) · [Ordered elections](ORDERED.md) · [Degree two](DEGREE.md)

**Theorem.** For each of sequential Phragmén and cost-utility MES without completion, deciding whether a unit-cost project submission game has a pure Nash equilibrium is $\Sigma_2^p$-complete under polynomial-time many-one reductions. Hardness holds with **exactly two proposers, all costs one, exactly two approving voters per project, and no two projects with the same pair of approvers**. A fixed lexicographic priority order suffices. The two reductions use the same projects, owners, voters, and order. Only the budget changes. Section 7 gives a further version with at most three approvals per voter and linear size.

In the model of Faliszewski et al. (arXiv:2508.09741, Sections 2–4), each proposer submits any nonempty subset of its projects. A player's payoff here is the number of its funded projects. We use the literal-selection idea of Theorem 4.3. Instead of attaching a separate game with no equilibrium, we give the two players incompatible payoff guarantees whenever the inner player can answer every outer assignment. The proof accounts for arbitrary omissions. A source note at the end explains why we avoid relying on the specific equilibrium proposed in the original reduction.

## 1. Source problem

Start with a CNF $F(X,Y)$ having three literal positions per clause, with repetitions allowed. The question is

$$
\exists X\;\forall Y\;\neg F(X,Y). \tag{1}
$$

This is $\Sigma_2^p$-complete. Indeed, write any predicate at this level as $\exists X\,\forall Y_0\,R(w,X,Y_0)$ for polynomially bounded strings and a polynomial-time test. For fixed input $w$, unroll the test into a polynomial-size Boolean circuit for rejection, with fan-in at most two. Use one variable per gate and clauses forbidding every incorrect input/output row of its truth table, plus a unit clause requiring rejection. Each forbidden row needs at most three literals. Repeat literals to pad shorter clauses. Put all gate variables in $Y$ along with $Y_0$. For fixed $X$, the CNF has an extension exactly when some $Y_0$ makes the test reject. This gives (1), and membership follows from its quantifiers.

We turn $F$ into binary constraints. The outer player $E$ controls the Boolean variables $X$ and three fresh bits $z_1,z_2,z_3$. The inner player $A$ controls the Boolean variables $Y$ and the following **selectors**.

* For each clause $j$, a selector $s_j\in\{1,2,3\}$ chooses a literal position. For each position $i$ with underlying variable $u$, forbid the pair $(s_j=i,u=d)$ where $d$ makes that literal false.
* For $i=1,2,3$, a Boolean selector $t_i$ must equal $z_i$. Forbid both unequal pairs.

Every forbidden pair involves one selector and one ordinary (nonselector) variable. Let $a$ and $b$ count all variables of $E$ and $A$, respectively, and let $s$ count the selectors, included in $b$. If necessary, add one unused ordinary Boolean variable to $A$ so $a+b-s$ is even.

Call an assignment **valid** if it avoids all forbidden pairs. For any fixed outer assignment, a valid inner completion exists exactly when $F(X,Y)$ is satisfiable over $Y$. The inner player can choose a true position in each satisfied clause and copy the three outer bits. Conversely, each position chosen in a valid assignment is true. Hence (1) asks if some outer assignment has **no valid inner completion**. The three equalities leave this question unchanged. Later they will let $E$ force three separate violations against a fixed inner strategy.

## 2. Election as an ordered matching

Regard voters as vertices and a unit project as an edge joining its two approving voters. For any submissions, scan the submitted edges once in priority order, accepting an edge if both endpoints are still free, and marking them used. Call this the *scan*, even when we analyze it beyond an election's budget.

* In sequential Phragmén no project is affordable before time $1/2$. At that time each voter has $1/2$. Buying an edge clears both accounts, so the purchases at that time are precisely the scan, truncated to the first $B$ acceptances if necessary. If the scan has fewer than $B$ acceptances, later purchases are possible. We will only need guaranteed early purchases and the overall bound of $B$ seats.
* In MES, when the number of voters is $N$ and $B=N/2$, each voter starts with $1/2$. An edge is affordable exactly when both endpoints are still free, at minimum price parameter $1/2$. Buying it exhausts both balances. Hence the entire outcome is the scan.

## 3. Projects and priority

Use the following five groups in the order given, with any fixed ordering within groups. For a fixed lexicographic rule, assign project names in this order. All voters introduced as fresh are distinct.

1. **Choices.** Give every variable $u$ its own three voters. Label one voter $u[d]$ for each domain value $d$, leaving one voter unlabelled for a Boolean variable. The project for value $d$ is the edge on the two voters other than $u[d]$. It belongs to the player controlling $u$. Thus for a ternary variable the projects are the three edges of a triangle, and for a Boolean variable they are two of those edges.
2. **Tests, owned by $E$.** For each forbidden pair $(v=i,u=d)$, with selector $v$, add the edge $\{v[i],u[d]\}$.
3. **Pool, owned by $E$.** Introduce $s-1$ fresh voters. Join every one of the $3s$ voters of selector triples to every pool voter by a project.
4. **Reserve, owned by $A$.** One edge $f$ joins two fresh voters.
5. **Bonus, owned by $A$.** Introduce one fresh voter $g$ and join $g$ by a project to each of the $3s$ voters of selector triples.

The number of voters is $N=3(a+b)+s+2$, even by construction. Set

$$
 B_{\rm Phr}=a+b+s,\qquad B_{\rm MES}=N/2.
$$

The graph is simple. In particular, repeated literals use distinct selector positions. The pool uses $3s(s-1)$ edges and the whole construction has polynomial size.

### Counting facts

In the scan, exactly one choice is accepted for each variable with at least one submitted choice, namely its first submitted choice. This happens independently across variables. These choice acceptances all fit at time $1/2$ under Phragmén, since there are at most $a+b$ of them. They are final under MES. Statements about choices, defaults and intermediate projects refer to the scan. In Phragmén only the first $B$ scan acceptances are guaranteed at time $1/2$. Later purchases, possibly including a second choice, are bounded by the remaining seats. A represented variable leaves exactly its chosen value voter free. An omitted variable leaves all three voters free. We use the **represented assignment** throughout, even if both choices of a Boolean variable or all three choices of a selector were submitted.

If all variables are represented, the tests with both endpoints free immediately after choices are exactly the violated constraints (one test per violated forbidden pair). More generally, fix a complete outer assignment with no valid inner completion. For *any* inner submissions at least one test has both endpoints free after choices. To see this, extend the represented inner values arbitrarily to a full assignment. Some forbidden pair occurs in the extension. Both of its value voters were free before extending, since an omitted variable left all its voters free. Consequently, if $E$ submits all tests, the scan accepts at least one.

Suppose $h$ selectors are omitted. Immediately after choices there are

$$
 L=s+2h
$$

free selector voters. Each accepted test and each accepted pool edge consumes exactly one of these. If $r$ tests are accepted and $E$ submits the whole pool, the scan accepts in total

$$
 r+\min\{L-r,s-1\}=\min\{L,r+s-1\} \tag{2}
$$

tests and pool edges. Indeed, the remaining pool graph is complete bipartite, so a greedy matching cannot leave a free vertex on both sides. In particular, $r\ge1$ gives at least $s$ such purchases in the scan. If $h=0$ and $r\ge1$, this consumes all selector voters that survived the choices. At most one bonus edge can be accepted, and when all are submitted it is accepted exactly when some selector voter remains free.

Finally, against **any fixed inner submissions**, $E$ can represent all its variables and ensure $r\ge3$ in the scan. For each represented $t_i$, choose $z_i$ opposite to its represented value. If $t_i$ is omitted, either value of $z_i$ works, since both value voters of $t_i$ are free. Submit all tests. Each equality then supplies an available test, and these three tests are disjoint from each other and all clause tests. This argument uses best responses to fixed strategies, with no assumption that play is sequential.

## 4. If (1) is true

Take an outer assignment with no valid completion. Let $E$ submit just its chosen value per variable and all tests and pool edges. Let $A$ choose any full inner assignment, submitting one choice per variable, the reserve, and all bonus edges.

All $a+b$ choices are purchased. At least one test is purchased and (2) gives exactly $s$ test and pool purchases together. Thus $E$ receives $a+s$. All selector voters have been used.

**Phragmén.** The budget is full, giving $A$ payoff $b$. If $E$ deviates, the $b$ inner choices still win, so $E$ cannot improve. If $A$ deviates, the no-completion property still ensures at least one accepted test in the scan. Equation (2) ensures at least $s$ test and pool purchases there. The first $s$ of these fit at time $1/2$, since at most $a+b$ choices precede them. Hence $E$ still wins at least $a+s$, leaving $A$ at most $b$ seats, even counting any later purchases.

**MES.** The reserve wins and no bonus wins, giving $A$ payoff $b+1$. For fixed full inner choices there are only $s$ free selector voters after choices, so $E$ can never exceed $a+s$. An inner deviation omitting any variable earns at most $(b-1)+1+1=b+1$ from choices, reserve, and bonus. With all inner variables represented there is still a violation, so (2) again exhausts all $s$ available selector voters and no bonus wins. This proves equilibrium for both rules.

## 5. If (1) is false

Every complete outer assignment now has a valid inner completion.

### Phragmén

Against any inner strategy, $E$ can force at least $a+s$ by representing all its variables, forcing the equality violations, and submitting all tests and pool edges. The first $s$ test and pool purchases in (2) fit at time $1/2$. Independently, $A$ can guarantee $b$ by representing all its variables. Since the guarantees sum to the budget, at any equilibrium the payoffs must be exactly $(a+s,b)$.

Fix any purported equilibrium and keep $E$'s submissions fixed. Let $A$ represent every inner variable and submit $f$. If some outer variable is omitted, choose the inner values arbitrarily. There are at most $a-1$ outer choices and at most $s$ accepted tests and pool edges combined, since full inner choices leave only $s$ free selector voters. If instead all outer variables are represented, choose a valid inner completion. Then no test can win in the scan and only $s-1$ pool voters exist. **In either case**, at most $a+s-1$ projects of $E$ are bought before $f$. Together with $b$ inner choices this leaves a seat for the disjoint reserve at time $1/2$. The payoff $b+1$ contradicts equilibrium.

### MES

At any putative equilibrium $A$ gets at least $b+1$ by the option of submitting full choices and $f$. Since at most one reserve and one bonus can win, at most one inner variable can be omitted. In particular $h\le1$ and $L\le s+2$.

Fix these inner submissions. The outer payoff is bounded by $a+L$, since each nonchoice win of $E$ consumes one free selector voter. This bound is attainable. Choose all outer values with the three equality violations and submit all tests and pool edges. Then $r\ge3$ and (2) gives $\min\{L,r+s-1\}=L$. Consequently at equilibrium $E$ must represent all outer variables and use all $L$ available selector voters. No bonus can win, so $A$ gets exactly $b+1$.

Now let $A$ submit a valid full completion of those represented outer values, together with $f$ and all bonus edges. No test can win. The pool consumes at most $s-1$ of the $s$ available selector voters, leaving at least one for a bonus. The resulting payoff $b+2$ is a strict improvement. This contradiction completes hardness.

## 6. Membership

A profile has polynomial length. Universally quantify a player index and a replacement submission set, ignoring invalid encodings. The predicate compares the two payoffs by simulating the rule. These simulations take polynomial time even with exact arithmetic.

For unit-cost Phragmén, if $\tau_v$ is the last reset time (initially zero), each supported remaining project with supporter set $S$ has next purchase time $(1+\sum_{v\in S}\tau_v)/|S|$. Stop when the budget is full or no supported project remains. A common denominator for all reset times can be multiplied by at most $N$ per purchase, and the time increases by at most one per purchase. For MES, sort each project's supporters by current balance. If their total is at least one, find the minimum affordable price by successively saturating low balances. It is the remaining cost divided by the number of unsaturated payers at the last step, with equality at the largest balance allowed. Starting at denominator $N$, the common denominator for all balances again grows by a factor at most $N$ per purchase. Balances are bounded by the initial budget. Both procedures take at most the number of projects in purchases and use polynomially many bits. Thus the existential profile and universal deviation test give membership in $\Sigma_2^p$.

## 7. A strengthening with at most three approvals per voter

**Corollary.** For each rule, hardness still holds for two proposers when the projects form a simple graph on voters of maximum degree three. This version uses linearly many projects and voters in the size of the quantified CNF.

Here is a separate refinement of the construction. It uses one equality instead of three, a path instead of the complete pool, and different owners of some intermediate projects for the two rules. We specify those owners below. All projects still have unit cost and two supporters.

### Bounded occurrences and choices

Use (1), adding a tautological three-position clause on a fresh inner variable if necessary so there is at least one clause. For each ordinary variable $u$ with $k>0$ occurrences, replace those occurrences by separate fresh **inner** variables $u_1,\ldots,u_k$ and add the binary implication clauses around the cycle
$$
u\to u_1\to\cdots\to u_k\to u.
$$
The cycle forces all copies to agree in any satisfying assignment. This preserves satisfiability over the inner variables for every fixed outer assignment. Each original outer variable now occurs at most once with each sign. Every ordinary inner variable occurs at most twice with each sign.

Use a selector with one value per position for every clause, including the binary clauses. Use one fresh guard equality $t=z$ with Boolean selector $t$ and outer bit $z$. Order the $s\ge2$ selectors with $t$ first. As before, $a,b$ count the outer and inner variables including the new variables, and selectors count toward $b$. A valid completion exists under exactly the same condition as before.

Keep the choice triples in Section 3. After all choices put one additional edge of $A$ for each outer variable, including the guard bit $z$, joining its two labelled value voters. This **default** wins in the scan if submitted precisely when the outer variable is omitted. It then blocks both value voters from tests. No default is available when $E$ makes all its choices.

### Intermediate projects

Call a voter *free* if it has not been used in the scan. We use two operations, with each operation's projects consecutive in priority order.

* A **relay** from $u$ to a fresh $u'$ introduces a fresh voter $d$ and the edges $ud,u'd$ in that order. With both submitted it buys one edge and leaves $u'$ free exactly when $u$ was free. If just one edge is bought under arbitrary submissions, a free output still requires a free input, but a free input may be discarded. All relays belong to $E$ for Phragmén and to $A$ for MES. Let $H$ count the relays.
* A **merge** of $u,v$ introduces fresh $d,w$ and the edges $ud,vd,wd$ in that order, owned by $E$. With all submitted exactly one wins and the output $w$ is free if and only if at least one input was free. When at most one input was free, no free input remains afterwards. Let $R$ count the merges.

After defaults, use the following groups in order.

1. **Tests.** For every labelled selector voter except those of the guard, first relay it to a fresh voter. Use that output as the selector endpoint of its unique forbidden-pair test. For the guard use its original labelled voters directly. As before, the other test endpoint is the ordinary value voter of the forbidden pair. All tests belong to $E$. After all tests, relay every selector-side test endpoint once more. Call these last outputs the leaves of their respective selectors. In particular the guard has no relay before its tests.
2. **Merges.** For each selector merge its first two leaves, and for a ternary selector merge that output with its third leaf. Call the final output its root $w_j$.
3. **Pool.** Introduce $s-1$ new voters $p_1,\ldots,p_{s-1}$. Process the roots in order. The first root has one project $w_1p_1$. For $1<j<s$, first offer $w_jp_{j-1}$, then relay $w_j$ to $w'_j$, then offer $w'_jp_j$. The last root has just $w_sp_{s-1}$. All projects incident to a pool voter belong to $E$. The terminal vertices are $w_1,w_s$ and the $w'_j$ for interior indices.

With all pool projects and relays submitted, if $k$ roots are free, exactly $\min(k,s-1)$ pool voters are matched. Before the first missing root, each consecutive free root takes the pool voter on its right. After a gap, every free root takes the one on its left. We also use a one-sided version. If every pool edge is submitted and every interior relay buys one edge but may discard its input, then **no terminal vertex remains free when fewer than $s$ roots start free**. Indeed, the first and interior terminals, when available, can always buy with their fresh right neighbor. For the last terminal to survive, $p_{s-1}$ must already have been taken by the preceding root. Each interior root taking its right neighbor requires that its left neighbor was already taken. Iterate back to the first root. This requires all $s$ roots to have started free.

### Phragmén

End with the disjoint reserve $f$ owned by $A$. Set $B=a+b+H+R+s$. Recall that $E$ owns all relays here.

Whenever $E$ submits all its intermediate projects and at least one test wins in the scan, the scan accepts at least $H+R+s$ intermediate projects. Indeed, every relay and merge buys one. If $r\ge1$ tests win, at least $s-r$ roots are free, since every selector untouched by tests has at least one free labelled value voter after choices, even when omitted. Thus tests and pool edges together yield at least $r+\min(\max(0,s-r),s-1)\ge s$ wins. These guaranteed counts fit at time $1/2$ when $E$ makes all choices, since at most $b$ inner choices precede the intermediate projects.

For a yes instance choose an outer assignment without a valid completion and submit all intermediate projects. Any inner strategy still leaves an available test, by the extension argument of Section 3. With full inner choices the payoffs are therefore $(a+H+R+s,b)$. The outer player cannot displace any of the $b$ inner choices. The inner player cannot displace the guaranteed outer purchases even if some later purchases occur. In a no instance $E$ can force the same lower bound against any inner strategy by choosing $z$ to force a guard violation, as in Section 3. Thus at equilibrium $A$ must receive exactly $b$.

If $E$ leaves any outer variable unrepresented, $A$ can take full choices and a default, improving immediately. Otherwise $A$ chooses a valid completion and submits $f$. Under **arbitrary** intermediate submissions by $E$, each pretest relay and its test together buy at most one. If the ordinary endpoint was free after choices then the original selector input was occupied by validity, so the relay can buy only by using the test endpoint itself. If the ordinary endpoint was occupied the test cannot win. Neither guard test wins. All other relays and merges buy at most one each, and there are only $s-1$ pool voters. Hence at most $a+H+R+s-1$ outer purchases precede $f$, which wins as the extra inner seat. This excludes equilibrium.

### MES

Here $A$ owns the relays. Use a final bonus group in place of $f$. List the leaves, the nonroot merge outputs, and the terminal vertices as $v_1,\ldots,v_D$. Introduce $D$ fresh voters $q_i$ and $K=D-1$ fresh voters $c_i$. All bonus projects belong to $A$. They are $v_iq_i$ for all $i$, and $c_iq_i,c_iq_{i+1}$ for $i<D$. The $K$ disjoint pairs $c_iq_i$ guarantee $K$ wins. At most $K+1$ can win, and this is attainable precisely when at least one listed $v_j$ is free. Indeed, submit $v_jq_j$, the pairs $c_iq_i$ for $i<j$, and $c_iq_{i+1}$ for $i\ge j$. The index $j$ can be computed from earlier submissions in a best response. If needed, add one ordinary unused Boolean variable for $A$ to make the voter count even, updating $b$. Use budget half the voter count.

Suppose all inner variables are represented and every relay buys one edge. For each selector at most one labelled input is free, so at most one test wins there. If a test wins there is no free leaf for that selector. Otherwise at most one leaf is free. Let $r$ count winning tests and $\ell$ count free leaves immediately afterwards, following the output relays. Then $r+\ell\le s$. There can be at most $\ell+R$ merge and pool wins together, and **at most $\ell+R-1$ if a listed vertex remains free for the bonus**. To see this, start with the free leaves and add one fresh output per merge. Each merge or pool win consumes one such available vertex. Each interior pool relay can only transfer or discard availability. When both edges of every relay are submitted, no availability is discarded. In that case the number of free listed vertices before bonuses equals $\ell+R$ minus the number of merge and pool wins. In particular an interior root that is still free when its relay begins is consumed by the first relay edge, leaving its terminal vertex free instead.

For a yes instance let $E$ play a full outer assignment with no valid completion and submit every test, merge and pool edge. Let $A$ play full choices, all relays and the $K$ baseline bonus pairs. At least one test wins. All remaining available selector inputs pass through merges and fit in the pool. Payoffs are
$$
(a+R+s,\ b+H+K).
$$
The accounting bounds $E$ by its current payoff even if it changes its choices or withholds any projects. For $A$ to improve, it must win every choice and one edge per relay, and obtain the extra bonus. If all $s$ roots were free, every selector's value would have survived the pretest relays and no test could have won. This contradicts the absence of a valid completion. Thus fewer than $s$ roots are free. Each merge consumes every available input because it sees at most one. The one-sided pool property excludes any free terminal. No listed vertex remains for the extra bonus.

For a no instance fix arbitrary outer submissions omitting $m$ outer variables. The inner player can attain its absolute upper bound
$$
b+m+H+K+1.
$$
Extend the represented outer values arbitrarily and play a valid inner completion. Submit all defaults and relays. The $m$ defaults block both values of every missing variable. Hence no test can win, even if $E$ withheld some tests. There are $s$ free leaves, and at most $R+s-1$ merge and pool wins. Faithful relays discard nothing, so some listed vertex remains free and $A$ can take the extra bonus.

At any purported equilibrium this upper bound must be attained. In particular one choice per inner variable and all available defaults win, each relay buys one edge, and a listed vertex is free just before bonuses. With $r,\ell$ as above, $E$ therefore earns at most
$$
a+r+\ell+R-1.
$$
We give a strict improvement against these fixed inner submissions, even if $A$ has strategically omitted some relay edges.

* Keep the represented nonguard outer values, fill all omissions, and choose $z$ opposite the represented $t$. Submit just the previously winning nonguard tests and the newly available guard test. Every retained test still wins. It could not have used any omitted outer variable, since that variable's default won. The nonguard selector inputs are unchanged, and the guard test uses disjoint original voters with no preceding relay.
* The winning nonguard tests and the free nonguard leaves are therefore unchanged, since their output relays face the same inputs. Submit all merge edges. For each $j\ge2$ submit just the first pool edge $w_jp_{j-1}$ and submit no pool edge for the guard. These first edges use distinct pool voters and occur before their respective interior relays. Every free nonguard leaf thus yields a pool purchase, and all $R$ merges buy one edge.
* The guard previously contributed at most one to $r+\ell$ and now yields a test win. Its later relay outcomes cannot affect the nonguard purchases, since its pool edge is omitted. Hence the new payoff is at least $a+r+\ell+R$, a contradiction.

Finally, the degree bound follows directly from incidence counts. A labelled outer voter has one choice, one default and at most one test. A labelled ordinary inner voter has one choice and at most two tests. Ternary selector voters have two choices and one relay edge. A guard value voter has one choice, one test and one relay edge. Each intermediate test endpoint has two relay edges and one test. Leaves and nonroot merge outputs have at most two intermediate edges and one bonus edge. A root or terminal has its generating edge and at most two later edges. All remaining voters have degree at most three. The projects are distinct pairs throughout, and all replacements have linear total size.

## Source note on Theorem 4.3

There is a specific obstruction to using the stated unsatisfiable-case profile verbatim. In the [v2 source of arXiv:2508.09741](https://arxiv.org/src/2508.09741v2) (lines 983–986 and 1053–1065, with the MES adaptation at line 1620), one supporter each of $p_2,p_3$ also supports every clause. Both belong to the 36 supporters of $p_1$. In the proposed profile $p_1$ is bought first at time $1/36$. Hence even a clause with all three of its literal voters untouched has at most $6/6-2/36<1$ at time $1/6$. Under MES the same bound holds for the remaining total balance after buying $p_1$. No clause can block $c^*$ at the relevant step.

For an explicit unsatisfiable example take all eight sign patterns of a clause on three distinct variables and pad to $w=6$ with unused variables. Give $L$ one positive literal per variable, as allowed in the proposed profile. The purchases before the literal projects are $p_1,q_2,q_3$. Adding $c^*$ to $L$'s submission leaves all six literals funded and buys $c^*$ with six untouched voters. It precedes the remaining gadget and artificial projects in priority, and $3+6+1\le w+5$ for Phragmén. In MES the initial balances are $1/6$. Thus $L$ improves from six to seven under either rule. This concerns the proposed profile specifically. The reductions above independently establish the complexity result.

[profile.py](profile.py) reconstructs this deviation from the voter groups in the source figure and checks the purchases using exact fractions. With six variables and eight clauses the Phragmén instance has 162 voters, 40 potential projects and budget 11. The MES version omits the 11 artificial projects and their 66 voters, leaving 96 voters, 29 potential projects and budget 16. In both versions the largest balance any clause can draw at the relevant step is $17/18$.
