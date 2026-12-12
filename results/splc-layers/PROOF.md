# Merging segments can lose Lindahl equilibrium

[Question and sources](README.md) · [Lean proof](../../lean/SplcLayers.lean) · [Rational checks](verify.py)

**Claim.** A well-behaved public-goods instance with separable piecewise-linear concave utilities can have a unique optimal payment matrix in the capped program on its segments, yet no personalized prices on its original projects support the resulting allocation. This can happen with two equally funded participants, two projects, and just one change of slope. The allocation is in the core, and another allocation is a Lindahl equilibrium.

## The market

Each participant has one unit of budget. Write $(a,b)$ for the amounts of projects $A,B$. Both amounts lie in $[0,2]$. An allocation also satisfies $a+b\le 2$. Take

$$
u_1(a,b)=2a+6\min(a,1)+8b,\qquad u_2(a,b)=8a+2b.
$$

We use [Kroer and Peters’ Definition 1](https://arxiv.org/pdf/2503.16414v3#page=7). Each participant faces a nonnegative personal unit price for each project. The common allocation must be affordable and maximize each participant’s utility over the entire box subject to that participant’s budget. Each project’s prices sum to at most one, with equality on positive funding.

In the [segment reduction](https://arxiv.org/pdf/2503.16414v3#page=32), the first and second units of $A$ become separate projects $A_1,A_2$. Project $B$ has only one segment.

| | $A_1$ | $A_2$ | $B$ |
|---|---:|---:|---:|
| Capacity | 1 | 1 | 2 |
| First participant’s slope | 8 | 2 | 8 |
| Second participant’s slope | 8 | 8 | 2 |

These are exactly the slopes of the two utilities. The common subdivision is minimal because the first participant’s slope falls from 8 to 2. Every slope exceeds one, as required by the normalization of [Program (16)](https://arxiv.org/pdf/2503.16414v3#page=24). Each participant likes segments of total capacity four. This exceeds the combined budget of two, so the instance is well-behaved.

## A segment equilibrium

Consider funding and prices in the displayed column order,

$$
z=(1,1/2,1/2),\qquad
p_1=(1/2,1/5,4/5),\qquad
p_2=(1/2,4/5,1/5).
$$

Each column’s prices sum to one. Each row costs exactly one at $z$. For either participant, write $v_i$ for the row of slopes. At every affordable segment bundle $w$ within the caps,

$$
v_i\cdot w=10p_i\cdot w+3w_1\le 13.
$$

Both attain 13 at $z$. This checks individual demand even when the comparison bundle would cost more than two to produce. All valuations are positive, so the equilibrium is zero-respecting. The first segment is full, and merging gives

$$
x=(3/2,1/2),\qquad u_1(x)=u_2(x)=13.
$$

## No prices support the merged allocation

Suppose the first participant’s prices on $A,B$ were $r,s$. Since both projects receive funding, the second participant would pay $1-r,1-s$ per unit. Affordability for that participant gives

$$
\frac32(1-r)+\frac12(1-s)\le1.
$$

Nonnegativity of both prices implies $r\ge1/3$ and $s\le1$. The first participant can therefore afford $y=(1,2/3)$. Indeed,

$$
r+\frac23s
=\left(\frac32r+\frac12s\right)-\frac12r+\frac16s
\le 1-\frac16+\frac16=1.
$$

Here the term in parentheses is the first participant’s cost at $x$. But $u_1(y)=40/3>13$. This one deviation defeats **every** possible reassignment of prices, and even satisfies $1+2/3\le2$.

## The program selects this allocation uniquely

Write $d_{ij}$ for a nonnegative payment on segment $j$ and $z_j=\sum_i d_{ij}$. Each row sum is at most one and each $z_j$ is at most its capacity. The program maximizes

$$
\sum_{i,j}d_{ij}\bigl(\log v_{ij}-\log(d_{ij}/z_j)\bigr),
$$

with zero contribution at a zero payment. For any column let $S_j=\sum_i v_{ij}$ and $h_{ij}=z_jv_{ij}/S_j$. If $d_{ij}>0$, the inequality $\log t\le t-1$ gives

$$
d_{ij}\log(v_{ij}z_j/d_{ij})
\le d_{ij}\log S_j+h_{ij}-d_{ij}.
$$

Equality holds exactly when $d_{ij}=h_{ij}$. The same bound and equality condition hold when $d_{ij}=0$, since the two sides are then $0$ and $h_{ij}$. Thus the entire column contributes at most $z_j\log S_j$, with equality exactly at the indicated shares. This also covers a zero column.

The column sums of slopes are $16,10,10$. It follows that the objective is at most

$$
(z_1+z_2+z_3)\log 10+z_1\log(16/10)
\le 2\log 10+\log(16/10).
$$

The payment rows $(1/2,1/10,2/5)$ and $(1/2,2/5,1/10)$, obtained by multiplying the above prices by the funding in each column, attain both bounds. Equality requires $z_1=1$, both budgets tight, and every payment at its indicated share. Writing $z_2=t$ and $z_3=1-t$, the first budget reads

$$
1/2+t/5+4(1-t)/5=1.
$$

Hence $t=1/2$. The payments and the funding are unique. No choice among optimizers avoids the failure.

## What survives

A singleton can buy public goods of total amount at most one with its own budget, yielding utility at most eight. At every allocation,

$$
u_1(a,b)+u_2(a,b)=10(a+b)+6\min(a,1)\le26.
$$

At $x$ equality holds. Thus neither singleton can gain, and the pair cannot make both participants weakly better off with a strict improvement for either. This verifies core membership directly, as predicted by [Proposition 3](https://arxiv.org/pdf/2503.16414v3#page=33).

The original market has an equilibrium at $(1,1)$ with price rows $(1/5,4/5)$ and $(4/5,1/5)$. The prices clear and both budgets bind. The first utility is at most ten times personal cost plus six. The second is ten times personal cost. Both bounds are attained.

In fact, a different segment equilibrium can lead to that balanced allocation. Take $(1,0,1)$ with price rows $(1/5,1/5,4/5)$ and $(4/5,4/5,1/5)$. The first person’s segment utility is ten times personal cost plus six times funding of the first segment. The second person’s segment utility is ten times personal cost. Again both attain the bounds and all columns clear. This last observation illustrates the distinction between the set of all segment equilibria and the set of program optimizers.
