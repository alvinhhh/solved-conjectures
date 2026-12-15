# Stable housing when each applicant approves one unit

[Question and verification](README.md) · [Exact checks](verify.py)

**Theorem.** For the Simpson index, deciding existence of an agent-stable assignment and constructing one when possible take polynomial time if every agent approves at most one unit. There is no restriction on the number of units per house, the number of applicants per unit, the label set or the initial multiplicities.

This answers the question immediately after the proof of [Böhm et al., Theorem 7(iv)](https://arxiv.org/pdf/2612.16908v1#page=9). We use their [definitions in §2](https://arxiv.org/pdf/2612.16908v1#page=5).

## Which moves block?

Each agent carries a label. Each house has an initial multiset of labels, augmented by the labels of agents assigned to its units. An assignment matches agents to approved units, at most one per unit. A house with label counts $d_\ell$ has total $T=\sum_\ell d_\ell$, square sum $Q=\sum_\ell d_\ell^2$, and score $-Q/T^2$ when $T>0$, or $-2$ otherwise. Every unit, vacant or occupied, has its house's score. So does every resident. Unmatched agents have score $-2$.

An approved pair breaks agent stability when assigning the applicant to that unit, evicting any occupant, strictly improves the applicant's score and weakly improves the unit's score. Agents with no approvals can be ignored. All other agents appear at just one unit, so houses are independent, as in Theorem 7(iv). Within one house, a choice at one unit never uses an applicant of another. Every unchosen applicant is unmatched and strictly gains from entry, since the new house score is at least $-1$. Stability therefore requires the unit to **strictly lose** from every such move.

Fix one house with $m$ units and initial counts $c_\ell$. Say a label is *offered* at a unit if at least one applicant there carries it. It is *eligible* there if exactly one does. At each unit choose an eligible label or vacancy. The final count $d_\ell$ is $c_\ell$ plus the number of units choosing $\ell$.

* **Occupied unit.** Eligibility is necessary. A second applicant of the chosen label could replace the occupant without changing the score. For a chosen label $i$ and a different offered label $j$, replacement keeps $T$ fixed and increases $Q$ by $2(d_j-d_i+1)$. This is strictly positive precisely when $d_i\le d_j$. Thus an eligible choice must minimize the final count among **all** offers, even labels that occur more than once at that unit.
* **Vacant unit.** An offer blocks if $T=0$. When $T>0$, adding label $j$ changes the square sum to $Q+2d_j+1$ and the total to $T+1$. Cross multiplication shows that the score strictly decreases exactly when
  $$F(d_j,T,Q)>0,\qquad F(x,T,Q)=(2x+1)T^2-(2T+1)Q.$$
  This test is increasing in $d_j$. A vacancy without applicants needs no test.

Together these conditions are necessary and sufficient. They allow a final direct check of any proposed assignment.

## The algorithm

Try each of the following prices $x$ independently, including a sentinel $B$.

$$\{c_\ell+r:\ell\text{ is an applicant label},\ 0\le r\le m\}\ \cup\ \{B\},
\qquad B=1+m+\max(\{0\}\cup\{c_\ell\}).$$

Minimize over the eligible choices and vacancies the integer objective

$$\Phi_x(a)=\sum_\ell d_\ell(a)^2+2x\,v(a),$$

where $v(a)$ counts vacant units. Take **any** optimum for that price and check it directly for agent stability. Keep the first stable assignment. Reject the house if every trial fails. Accept the instance exactly when every house succeeds, taking the union of the resulting matchings.

## A stable assignment supplies a price

Suppose a stable assignment exists. If no vacant unit has an offer, take $x=B$. Each chosen label already minimizes its count among offers at its unit and costs less than vacancy.

Otherwise take $x$ to be the smallest final count of a label offered at a vacant unit. This is one of the guessed prices. We have $T>0$ and $F(x,T,Q)>0$. Keep $x$ fixed. While some occupant has current label count $d>x$, remove that occupant. This lowers $T$ by one and $Q$ by $2d-1$. The precise change satisfies

$$F(x,T-1,Q-2d+1)-F(x,T,Q)=2Q+2(2T-1)(d-x-1)\ge0.$$

Here $T\ge1$ and $d\ge x+1$. The new total cannot be zero, since then the new square sum would also be zero, contradicting the strict inequality. Every label initially at or above $x$ stays at or above $x$, and smaller counts never change. Thus every offer at an original vacancy still has count at least $x$. At a newly vacated unit the removed label originally had count above $x$, and all offers there were at least as high by original stability. All those offers also end at or above $x$.

The process terminates in at most $m$ removals. A label still chosen at a unit now has count at most $x$. It is still a minimum among offers there. Indeed, offers whose counts decreased end at or above $x$, and all unchanged rivals were at least as high as the original choice. Eligibility is unaffected. This proves stability of the resulting assignment $a$.

In either case give vacancy price $p_\bot=x$ and each label price $p_\ell=d_\ell(a)$. At every unit $u$, the option $a(u)$ has minimum price among vacancy and **all** original offers. If $x\ne B$, we also have $T>0$ and $F(x,T,Q)>0$ at $a$.

## Why all tied optima work

For any assignment $b$ to eligible labels and vacancies, expanding the squares gives

$$\Phi_x(b)-\Phi_x(a)
=\sum_\ell(d_\ell(b)-d_\ell(a))^2
+2\sum_u\bigl(p_{b(u)}-p_{a(u)}\bigr).$$

Indeed, the initial counts cancel when counting the change in label payments. Every summand is nonnegative, so $a$ minimizes the objective. At any other optimum $b$, every individual summand must vanish. Hence all label counts agree with those at $a$, and each unit still uses an option of minimum price against all offers.

At occupied units this is precisely the necessary count comparison, and eligibility is built into the optimization. At a vacant unit every offered label has count at least $x$. If $x=B$, this rules out any offer there. Otherwise the common $T,Q$ give $F(x,T,Q)>0$ and every offered label passes the strict vacancy test. In particular, the position of vacancies can change between optimal solutions without creating a blocking pair. The trial for this price succeeds. Conversely, every assignment accepted passes the original stability test.

## Polynomial time

One implementation uses rectangular minimum-cost bipartite matching. Place the $m$ units on the left. On the right give each applicant label $\ell$ a list of $m$ distinct slots with costs $2c_\ell+2r-1$ for $r=1,\ldots,m$. Connect each unit to every slot of each label eligible there. Give each unit its own vacancy slot of cost $2x$. Find a minimum-cost matching covering the left side, charging the cost of each used slot. Such a matching always exists because of the private vacancies.

Any $k$ assignments to one label can use its first $k$ slots, and optimality forces such a prefix since the costs strictly increase. Their sum is $(c_\ell+k)^2-c_\ell^2$. Thus the cost is exactly $\Phi_x-\sum_\ell c_\ell^2$ at a minimum, and every assignment has a matching realizing that cost. This is also a unit-capacity min-cost flow formulation. Adding dummy left vertices with zero-cost edges to every slot gives an ordinary square assignment problem, solvable in polynomial time.

With $s$ applicant labels there are at most $1+(m+1)s$ trials. The number of slots and edges is polynomial in the explicit input size. Costs, totals, square sums and the cross products in the stability tests have polynomial bit length even for binary initial counts. No search loops over the values of those counts. Empty houses, units with no offers and labels present only initially require no special choices.
