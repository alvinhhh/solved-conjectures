# Full participation in the Bakers and Millers game

[Question and verification](README.md) · [Finite checks](verify.py)

**Theorem.** Deciding whether there is a pure Nash equilibrium with no agent at home is strongly NP-complete for general costs, even when the only regular costs are $1/4$ and $5/2$, every miller has the same constant cost, and every site offers the lower cost to exactly three bakers. In this family every full equilibrium is strict. Each of the other five cost classes in [Alimi et al., Figure 1](https://arxiv.org/pdf/2612.15868v1#page=3) has a polynomial-time algorithm that also constructs a full equilibrium whenever one exists.

## Payoffs and the decision problem

Use the [model of §2](https://arxiv.org/pdf/2612.15868v1#page=3), with explicitly listed agents, locations and nonnegative rational costs in binary. Home always gives zero. At a regular site $s$ with $b$ bakers and $m$ millers, a baker $i$ there gets $m/b-p_i(s)$ and a miller $j$ gets $b/m-p_j(s)$. A denominator is used only for an agent present. Entry from another site gives $m/(b+1)-p_i(s)$ or $b/(m+1)-p_j(s)$, respectively, using the counts before entry. A pure Nash equilibrium (PNE) forbids **strictly** profitable unilateral moves. Full participation means nobody stays home, but home remains available as a deviation.

A proposed full profile can be verified in polynomial time by counting the occupants and checking every destination, including home. This gives membership in NP. A profile with no agents always qualifies. With agents and no regular site the answer is negative. Below assume at least one regular site.

## General costs

Reduce from [Exact Cover by 3-Sets, Garey and Johnson SP2](https://intranet.csc.liv.ac.uk/~ped/teachadmin/COMP202/annotated_np.html). Given $3q$ elements and an indexed family of triples, make one baker per element, $q$ labelled millers, and one regular site per triple. An element baker pays $1/4$ at a site containing that element and $5/2$ elsewhere. All millers pay $5/2$ at all regular sites.

In a full PNE every occupied site contains both types, since a lone type would get negative utility. A miller comparing with home requires $b/m\ge5/2$. Thus $m/b\le2/5$ and no baker can pay the high cost. Only the three listed bakers can be present, so $b\le3$. Positive integral counts force $b=3$ and $m=1$. The occupied triples therefore cover every element exactly once.

Conversely, given an exact cover, send each baker to its covering triple and put one miller at each selected site. A baker receives $1/3-1/4=1/12$, and a miller receives $3-5/2=1/2$. Entering another occupied site gives at most $1/4-1/4=0$ or $3/2-5/2=-1$ respectively. Entering an empty site gives a negative payoff. Home gives zero. All deviations to different actions are strictly worse.

The reduction is polynomial and its rational cost alphabet is fixed. In fact the number of full PNE equals $q!$ times the number of indexed exact covers, since the only further choice is a bijection assigning the millers. No numerical growth or indifference is needed for hardness.

## Type-uniform costs

Let $B,M$ be the two population sizes and $k$ the number of regular sites. In the type-uniform class (TU), all bakers have a common site cost $p_B(s)$ and all millers a common $p_M(s)$. If a type is absent, use zero for its cost. Define the two entry payoffs

$$e_B(s,b,m)=m/(b+1)-p_B(s),\qquad e_M(s,b,m)=b/(m+1)-p_M(s).$$

For a given full profile let $E_B,E_M$ be their respective maxima over regular sites, using actual counts. A full profile is a PNE exactly when each present agent gets at least zero and at least the entry maximum for its own type. The entry expression at the agent's current site counts one fictitious extra competitor. It is at most the actual payoff there, so including that site cannot invalidate the test.

Guess both maxima from the lists of all entry values over sites and all $0\le b\le B$, $0\le m\le M$. For each guess pair process the sites in order. At $s$ allow counts $(b,m)$ precisely when both entry payoffs are at most their guesses and

$$
\begin{aligned}
 b>0&\implies m/b-p_B(s)\ge\max(0,E_B),\\
 m>0&\implies b/m-p_M(s)\ge\max(0,E_M).
\end{aligned}
$$

Start with the total $(0,0)$. At each site add any allowed pair to any reachable total and discard totals exceeding either population. Accept if $(B,M)$ is reachable after the last site for some pair of guesses. A PNE survives with its true maxima. Conversely the guessed values bound all actual entry payoffs, so exact attainment of either guess need not be enforced. Backtracking yields counts, and within each type the agents can be placed arbitrarily. This covers TU, agent-uniform (AU), location-type-uniform (LTU) and location-agent-uniform (LAU) costs.

## Location-uniform costs

In the remaining class (LU), each agent pays its own fixed cost at every regular site. If only one type exists, full participation is possible exactly when every cost is zero. Now suppose both types exist. Every occupied site in a full PNE must be mixed. At a pure site an agent would strictly increase its gross ratio by switching to a site containing the other type, with unchanged cost.

An agent comparing two regular sites can cancel its own cost. Guess upper bounds $R_B,R_M$ for the maximum gross entry ratios $m/(b+1)$ and $b/(m+1)$, again drawn from all count pairs. A mixed site with ratio $r=m/b$ must have

$$m/(b+1)\le R_B,\qquad b/(m+1)\le R_M,\qquad r\ge R_B,\qquad 1/r\ge R_M.$$

As above, true maxima give necessary tests, and guessed upper bounds make these tests sufficient for all regular deviations. Empty sites have zero entry ratios. Home comparisons require the baker costs assigned here to be at most $r$ and the miller costs at most $1/r$.

Sites are interchangeable. Order the mixed sites by nondecreasing $r$. Their baker positions now have nondecreasing allowable costs. Thus, if any assignment fits, one fits with bakers in order of increasing cost. Indeed, if two costs appear in reverse order, the larger already fits at the earlier position and therefore also fits at the later one. Swapping them is feasible. Miller positions have nonincreasing allowable costs, so the same exchange in reverse order puts the millers in decreasing cost order. Neither reordering changes any count or regular deviation test.

For each guess pair use states $(h,i,j,r_0)$ for the number of mixed sites, assigned prefixes of the two sorted lists, and last ratio. Begin at $(0,0,0,0)$. While $h<k$, append any mixed pair $(b,m)$ having $r\ge r_0$ and satisfying the four displayed inequalities. Check that the next $b$ baker costs and $m$ miller costs exist and meet the home constraints. The next state is $(h+1,i+b,j+m,r)$. Accept at any state with both lists exhausted, leaving unused sites empty. The sorting argument shows that every full PNE gives an accepting path. The transition tests show that every accepting path constructs a full PNE.

## Running time

Set $P=(B+1)(M+1)$. TU uses at most $(kP)^2$ guess pairs, $O(kP)$ states per pair and at most $P$ transitions per state. LU uses at most $P^2$ guess pairs and $O(kP^2)$ states per pair with at most $P$ transitions each. The prefix tests need only the largest cost in each new block. Ratios and costs are compared exactly in polynomial bit length. All bounds are polynomial because the agents and sites are explicit. Backtracking requires only a predecessor for each reached state.
