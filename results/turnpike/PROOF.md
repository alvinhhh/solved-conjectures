# The turnpike for arbitrary two-point job lengths

Consider the two conjectures in [Borst, Bruno, Coffman and Phillips, §4, author manuscript p. 11 (PDF p. 12)](https://www.cs.columbia.edu/~coffman/webpapers/Two-Atom.pdf#page=12). Take \(m\ge2\) identical machines. Decisions are made at integer times. A slot runs one unit on each assigned job, with at most one machine per job, preemption and migration allowed. In every slot, as many distinct unfinished jobs as possible must receive service. All jobs are available. Durations are independent with common law on \(\{a,b\}\), \(1\le a<b\) integers. The only information is how much service each job has received and whether it has finished. Minimize expected makespan. LAT means least accrued time first.

**Theorem.** Put \(k=b-a\). There exists an optimal state policy that takes the LAT action at every state with at least
\[
                  a k(m-1)+1+3m^2
\]
unstarted jobs. For \(a=1\) the sharper sufficient threshold \(k(m-1)+1\) holds. The first bound is only sufficient. It gives the turnpike also for \(1<a<b\), including the second question's two-machine case.

A job before its \(a\)-th service has a *test requirement* \(u\in\{1,\ldots,a\}\), the number of service units still needed to learn its duration. A job with \(u=a\) is fresh. At its test it finishes or produces a known residual of length \(k\). All tests, in any adaptive order and with a fixed ordering within each slot, give independent results of the original law. One can assign each new test the next unused result in an independent list. Only tests in earlier slots are available when scheduling.

An idle unit is an unused machine for one slot before the makespan. On every path \(m\) times makespan is total service plus total idle units. The total service law is fixed by the initial state, so it suffices to minimize expected idle units. We use the finite Bellman principle, since a work-conserving schedule serves at least one unit per nonterminal slot and each remaining job requires at most \(b\) units. History-dependent comparisons therefore certify optimal first actions of a state policy. Even if avoidable idling is allowed, its removal is harmless. Run a virtual policy, serve every requested job still unfinished in the real system, and fill spare machines with arbitrary distinct unfinished jobs. Each job stays at least as far advanced as virtually, and earlier observations can be hidden until needed.

## 1. Holding known work back

Suppose a specified class has more than \(k(m-1)\) as yet untested jobs with the same current test requirement. If an optimal first assignment contains a known job \(J\), one can replace it by another class member, retaining optimality.

This extends the exchange in the original paper’s Lemma 3.4. Fix a virtual optimal policy. The first services from now on of the original members of the class can be taken in label order, by symmetry of those not yet touched. Call these services starts, even if the jobs received work before the comparison. A virtual slot with a start and without \(J\) must occur, because \(J\) can run for at most \(k\) slots and share them with at most \(k(m-1)\) starts. Let \(t\) be the first such slot.

In the initial slot keep the virtual assignments except for \(J\), and start the next class member as well. In each later slot before \(t\) copy all non-start assignments and shift a batch of starts forward by one label, retaining a lead of one start. This is possible since at most \(k(m-1)\) starts have occurred virtually before \(t\). Hide the result of each start made early until its virtual time. Already started jobs agree after their virtual starts, with \(J\) one unit behind. In slot \(t\) the first start in the batch has already been performed, so give that place to \(J\), copying all other assignments. The two states then coincide. No future outcome is used to locate \(t\). The comparison may use the harmless virtual-idling convention above, and the initial action is already full.

Repeating the replacement proves the \(a=1\) claim. In general there are just \(a\) test requirements. Therefore, while the number \(n\) of untested jobs is at least
\[
                       H=a k(m-1)+1,
\]
some optimal action serves only untested jobs. We can and do select an optimal state policy with this property throughout. This does not yet prescribe the ages within that action.

## 2. A relaxation using the number of tests

Fix the initial list \(D\) of known residuals, all at most \(k\). While we perform no known work, let \(l\) be the number of long results so far, giving known list \(D_l\) consisting of \(D\) and \(l\) additional \(k\)'s. Write \(U=\sum_i u_i\) for total test work. Its residue \(\sigma=U\bmod m\) stays fixed across full slots of untested jobs, including slots with tests. The following quantities depend on \(D,\sigma\), which we suppress.

Set
\[
 F_l=H+3m(m-l)\quad(0\le l\le m),\qquad
 B_l=F_{l+1}+m=F_l-2m\quad(0\le l<m).
\]
Thus a new long result lowers the boundary. For \(l<m\) allow a stop when \(B_l\le n\le B_l+m-1\). The price \(M_l(n)\) is the minimum optimal expected future idle cost over all profiles of \(n\) test requirements between 1 and \(a\) whose sum has residue \(\sigma\), with known list \(D_l\) unchanged. This is a finite minimum. For \(a\ge2\), which we assume from now on, all residues occur, since \(n\ge m\) and one can use ones and twos.

For \(l\ge m\) set \(R_l(n)\) equal to the expected least nonnegative residue
\[
 \mathbb E\left[(-\sigma-\textstyle\sum D_l-kX)\bmod m\right],
 \qquad X\sim\mathrm{Bin}(n,\Pr(\text{long})).
\]
This is a lower bound, since it counts just the unavoidable rounding of the remaining total service. It satisfies the recursion of conditioning on one test.

For \(l<m\) and \(n\ge B_l\), define \(R_l(n)\) by the following finite decision problem. Stop at price \(M_l(n)\) if in the allowed band, or reveal one result for free, replacing \((l,n)\) by \((l,n-1)\) on a short result and by \((l+1,n-1)\) on a long one. The latter action is allowed only for \(n>B_l\). Take the smaller expected cost of the available actions. The continuation action is mandatory above the band. Use a fixed deterministic tie rule.

This gives a lower bound for the initial expected idle cost when \(n\ge F_0\). Indeed, follow the optimal policy from §1 to the first slot boundary in the stopping band or with \(l\ge m\). Before reaching it the number of tests still needed exceeds \(B_l+m-1\), so every slot is full and serves only untested jobs. In particular \(D_l\) and \(\sigma\) are as stipulated. A batch of at most \(m\) tests can be exposed one result at a time by the relaxation. Each exposure is permitted since the last starts with at least \(B_l+1\) untested jobs, and any increase of \(l\) only lowers the boundary. If \(l\) reaches \(m\) inside the batch, use the rounding recursion for the remaining tests. A slot with no tests leaves the relaxed value unchanged. At the first stopping boundary the price is at most the actual optimal continuation cost. Backwards expectation proves the lower bound. In particular the extra choice to stop inside a batch cannot invalidate it.

## 3. Reaching the bound without advance knowledge

We show that from any profile at level \(l<m\) with at least \(F_l\) fresh jobs and the stipulated residue and known list, expected idle cost at most \(R_l(n)\) is achievable. Moreover the first slot can use \(m\) fresh jobs. Induct backwards on \(l\).

For the terminal levels \(l\ge m\) we need only states with at least \(m\) fresh jobs. Here the rounding bound is achievable. Schedule all test work in \(\lceil U/m\rceil\) slots, full except possibly the last. This packing is possible since each \(u_i\le a\le\lfloor U/m\rfloor\). Distribute units cyclically across the first \(\lfloor U/m\rfloor\) slots after reserving one unit from each of \(U\bmod m\) distinct jobs for the final slot if the remainder is positive. Each remaining job fits because its requirement is at most the number of those first slots. Fill the unused machines of that slot from distinct already known \(k\)-jobs. The remaining deterministic work is at least \(mk-(m-1)\) and each job has length at most \(k\). Hence it packs in the rounded average number of slots by distributing each job's units to consecutive slots cyclically. Every realized total attains its rounding bound. In this deterministic tail, if a machine is idle while some unfinished job receives no service, move a later unit of that job into the vacancy. The sum of occupied slot indices strictly decreases, so this restores mandatory service and preserves the work bound.

Now fix \(l<m\). Trace the optimal relaxed decision on hypothetical successive short results until its first stop, say at \(s\in[B_l,B_l+m-1]\). Choose a profile attaining \(M_l(s)\).

**Reserve.** There is such a profile with at most \(m-1\) jobs that are not fresh. If at least \(m\) have requirements below \(a\), increase any \(m\) of those requirements by one each. This preserves the residue. A single full slot of deterministic preparation converts the new profile back to the old one, revealing nothing. Consequently the new profile is also minimizing. Iterate. This step is where the freedom to select the profile in the relaxation is used.

**Plan.** Reserve \(s\) of the current fresh jobs. Bring these down to the chosen requirements and bring every nonreserved untested job through its test. Do no known work. Planning these operations requires only the hypothetical short branch, since none of the operations uses the work after a test. The required number of units is \(W=U-\sum_{i=1}^s u_i^*\), a multiple of \(m\). Outside the reserve there are at least \(F_l-(B_l+m-1)=m+1\) fresh jobs. Thus \(W\ge(m+1)a>ma\). Put \(m\) nonreserved fresh jobs in the first slot. In the remaining \(W/m-1\ge a\) slots each job needs at most \(a\) units and total demand exactly fills the slots. Again assign each job consecutive cyclic slot indices and then execute in chronological order. No job is run twice in a slot and any test is its last planned service.

If all tests are short, finish any remaining preparation slots even if the last test came earlier. The plan ends at the chosen profile and we use its optimal policy. Otherwise interrupt the plan immediately **after the first slot reporting any long result**. In that slot take all the results. If the new level is \(l'>l\), at least
\[
                  s-(m-1)\ \ge\ F_{l+1}+1
\]
fresh jobs remain, since no more than \(m-1\) reserved jobs ever receive service. The residue is unchanged and all known work, including the new \(k\)-jobs, is untouched. Apply the induction hypothesis at \(l'\), or the terminal construction if \(l'\ge m\).

To compare expectations, couple the two procedures by test rank. Up to the first long or the all-short stop the planned tests use the exact relaxed continuation decisions along the short branch. After a first long, any remaining tests in its slot are mandatory continuations in the relaxation, since even after that slot at least \(s\ge B_l>B_{l+1}+m-1\) tests remain when \(l+1<m\). The same holds at any still higher nonterminal level. At terminal levels use the binomial recursion. Thus the expected relaxed continuation value at the end of this slot is exactly the value obtained by conditioning at the first long. The actual continuation costs at most this value. All preceding slots are full. This proves the induction without ever anticipating a test result.

At level zero the lower and upper bounds agree. Hence a first action on \(m\) fresh jobs is optimal whenever there are at least \(F_0\) of them. Choosing this Bellman minimizer at each qualifying state gives a single optimal state policy as claimed.

## Scope

This proof uses independence, identical two-point laws, integer decision times, service on distinct machines with preemption and migration, no release dates, and expected makespan. It gives no formula for optimal decisions in every smaller state. It requires no hypothesis about an order of hazards or about how ties within one slot are broken. No claim is made here for distributions with more than two possible durations.
