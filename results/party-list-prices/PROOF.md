# A Phragmén cost game without a pure equilibrium

[Question and verification](README.md) · [Formal statements](../../lean/PartyPrices.lean) · [Exact check](verify.py)

## Question

In [Strategic Cost Selection in Participatory Budgeting](https://arxiv.org/pdf/2407.18092v2#page=8), Faliszewski, Janeczko, Kaczmarczyk, Lisowski, Skowron and Szufa conjecture after Proposition 5 that a polynomial-time algorithm can find a tie order and a corresponding Phragmén equilibrium for every party-list profile with arbitrary delivery costs. The conference version, with Szwagierczak, marks the existence claim as conjectural in [NeurIPS 2025, Table 1](https://proceedings.neurips.cc/paper_files/paper/2025/file/6eb655da59bf93db6ad09582536c776c-Paper-Conference.pdf#page=5).

**Theorem.** Even when all delivery costs are positive and are equal within each party, a four-project party-list game can have no pure Nash equilibrium for any tie-breaking order.

A project reports any nonnegative real price. It receives that price minus its delivery cost if funded, and zero otherwise. Losing reports below cost are allowed. Voters each earn one unit of virtual money per unit time. Once the supporters of a project can pay its price, the project is funded if it fits the remaining public budget and discarded otherwise. Only a purchase resets the supporters' accounts. A fixed order resolves simultaneous purchases. Discarding a project as soon as it no longer fits makes no difference since the remaining public budget never increases.

## Instance

Take budget 100 and three disjoint electorates. Each voter approves exactly the indicated set.

| Voters | Projects | Delivery cost per project |
| ---: | --- | ---: |
| 78 | X, Y | 40 |
| 9 | I | 8.95 |
| 55 | E | 55 |

All decimals below are exact. Multiplying all prices, costs and the budget by 20 gives integral instance data and multiplies all event times by 20.

## Proof

Suppose there were an equilibrium. Denote the two prices in the first party, in increasing order with ties resolved by the fixed order, by $a\le b$. Write $p,q$ for the reports of $I,E$. A funded project must charge at least its delivery cost, since it could always report that cost to guarantee zero.

The first party's two purchase times are $a/78$ and $(a+b)/78$, the latter conditional on the first purchase. If the first project fails to fit, the second cannot fit either, so we can still process the second at this nominal time. The singleton times are $p/9,q/55$. In particular their relative order, including any tie, stays fixed when only an X or Y price changes. We say one project precedes another according to this list of events. A rejected project's price plus the prices of earlier purchases must strictly exceed 100.

**The two prices coincide.** If $E$ wins then $q\ge55$. If it loses then its price and all prior purchases together exceed 100, and these can use at most $142q/55$ of accrued money. Thus in either case $q>38.7$. With that report fixed, any first-party project going first in its party at a price of at most 50 wins. It precedes $E$, and an earlier $I$ would cost at most $9(50/78)<6$.

It follows that $a\ge40$. If $a>40$, either losing member could move strictly between 40 and $\min(a,50)$ and win. Hence both win in that case, implying $a\le50$. If $a<b$ we must have $a<50$ (otherwise both win above budget), so the cheaper project can raise its price strictly between $a$ and $\min(b,50)$ and still win. We conclude
$$
a=b=v,\qquad 40\le v\le50.
$$
The first project wins, and if $v>40$ both win.

**The small party wins.** If $I$ loses, let it report 8.96. This gives a time below 1, before the second purchase in the first party. If $q\ge55$ it also precedes $E$. If $q<55$, then $E$ originally lost, and only the first purchase could precede it among the original winners, so $q+v>100$. The first project still wins after the change, excluding $E$. In either case $I$ can buy at 8.96, a contradiction. Therefore $p\ge8.95$ and $E$ loses because $40+8.95+55>100$.

**Two possible deviations.** If $p>9.01$ then $v>44.99$. Otherwise $E$ could report 55.01, preceding both $I$ and the second purchase, and fit alongside the first.

Suppose first that $p>9.01$ or $v>45.31$. In either case $v>44.99$, both first-party projects win, and $p\le100-2v<10.02$. We claim $v+q>100$.

* If $E$ follows $I$ then $q\ge55p/9$. For $p>9.01$ use $44.99+55(9.01)/9>100$. Otherwise use $45.31+55(8.95)/9>100$.
* If $E$ precedes $I$ and follows the second first-party project, then $q\ge55(2v)/78$, again giving the claim. In the remaining case only the first project could have been bought before the rejection of $E$, which proves the claim directly.

Now $I$ can raise to 10.2. The first project still wins, so $E$ cannot win. Also $10.2/9<2v/78$. Thus $I$ wins at the higher price.

In the remaining case $p\le9.01$ and $v\le45.31$. Here $I$ precedes the second first-party project because $9.01/9<80/78$. We have
$$
v+p+q>100.
$$
Indeed if $E$ precedes that second project, this follows from its rejection. If it follows, then $q\ge55(80/78)>56$ suffices. Moreover if $v+q\le100$, then $I$ must precede $E$, since otherwise $E$ would have fit before both $I$ and the second project.

Let the second project raise to $v+0.1$. The first still wins. If $v+q>100$ this excludes $E$. Otherwise $I$ still precedes both $E$ and the second project, so it wins and $v+p+q>100$ excludes $E$ again. The second project therefore fits, since
$$
2v+0.1+p\le 2(45.31)+0.1+9.01=99.73.
$$
It makes a strictly positive profit greater than its old payoff, even if it originally lost. This is the last contradiction.

The argument rules out existence for every fixed order. It makes no claim about mixed equilibria or the complexity of testing individual instances.
