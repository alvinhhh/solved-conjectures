# Four desirability classes suffice for every shortest ordinary trade length from three onward

[Takeyama](https://zenodo.org/records/25076108) already gave the four-type existence result. We include an explicit construction to prove the positive direction of the classification and to exhibit the full set of trade lengths. A rough representation places winners at or above a quota and losers at or below it. Outcomes can be split on the quota.

**Theorem.** For every integer $k\ge 2$ there is a roughly weighted complete simple game on $5k$ voters with exactly four desirability classes whose nonzero ordinary trade lengths are exactly $(k+1)\mathbb Z_{>0}$. This answers the four-type case of [Freixas–Freixas–Kurz, arXiv:1603.00329v2, Question 8.5, p. 22](https://arxiv.org/pdf/1603.00329v2#page=22).

## A hyperplane in a four-dimensional box

Put $h=k-1\ge1$. Consider these linear forms on real triples, with the indicated closed intervals for their values.

| Form | Lower | Upper |
|---|---:|---:|
| $u=z+x-hy$ | $-h$ | $1$ |
| $v=z-hx+(h+1)y$ | $-h$ | $h+1$ |
| $s=z-(h+1)(x+y)$ | $-h-2$ | $1$ |
| $z$ | $0$ | $h$ |

Write

$$
 a=(h+1)(2h+1),\quad b=(h+1)^2,\quad c=1+h-h^2,\quad d=2h^2+6h+3.
$$

Direct substitution gives

$$
 au+bv+cs-dz=0. \tag{1}
$$

The map has rank three because the determinant for $(u-z,v-z)$ as functions of $(x,y)$ is $c\ne0$. Hence its real image is exactly (1).

Crucially, each integer point on (1) comes from an integer triple. Indeed,

$$
 cy=h(u-z)+(v-z),\qquad
 (h+1)^2y=(z-s)-(h+1)(u-z).
$$

Both right sides are integers. As $c\equiv-1\pmod{h+1}$, their two multipliers are coprime. This forces $y$ integral and then $x=u-z+hy$ integral.

Inside the box the bounds on $s,z$ give

$$
 -1\le (h+1)(x+y)=z-s\le 2h+2,
$$

so $0\le x+y\le2$. If $x<0$, then $y\ge1$ and $v\ge h+(h+1)>h+1$. If $y<0$, then $x\ge1$ and $u\ge1+h>1$. Thus both are nonnegative. The pairs $(2,0),(0,2)$ violate the upper bounds on $u,v$ respectively. The remaining four pairs give exactly the following five triples.

| Name | $(x,y,z)$ | $(u,v,s,z)$ | Decision |
|---|---|---|---|
| A | $(0,0,0)$ | $(0,0,0,0)$ | win |
| E | $(1,1,h)$ | $(1,h+1,-h-2,h)$ | win |
| B | $(1,0,0)$ | $(1,-h,-h-1,0)$ | lose |
| C | $(0,1,0)$ | $(-h,h+1,-h-1,0)$ | lose |
| D | $(0,0,1)$ | $(1,1,1,1)$ | lose |

In fact $(0,0)$ gives $z\le1$, each of $(1,0),(0,1)$ forces $z=0$ by the upper bound on $u$ or $v$, and $(1,1)$ forces $z=h$ by the lower bound on $s$. All five rows satisfy all intervals.

## The game

Use the descending price order, taking class sizes and per-voter prices

$$
 n=(h,h+1,2h+1,h+3),\qquad w=(d,a,b,|c|).
$$

The coordinate change from the box to coalition profiles is

$$
 p=(h-z,\ h+u,\ h+v,\ g(s)),\qquad
 g(s)=\begin{cases}
 h+2+s & h=1,\\
 1-s & h\ge2.
 \end{cases}
$$

It is an affine bijection of the integer boxes. The sign switch uses $c=1$ at $h=1$ and $c<0$ thereafter. Take quota $T=w\cdot p_A$, with $p_A=(h,h,h,g(0))$. The price excess is precisely the left side of (1). Profiles above quota win and those below lose. On the quota use the five decisions in the table.

All prices are strictly positive, and $d>a>b>|c|$ since $d-a=3h+2$, $a-b=h(h+1)$, and $b>|1+h-h^2|$. The quota is strictly between zero and the grand coalition price. Every proper superset of a winner wins, and swapping to a voter of higher price preserves victory. Voters in each group are interchangeable. A contains a voter from each of the first three groups and omits a voter from each of the last three. For each adjacent pair, swapping down from A loses strictly. This proves completeness and exactly four classes.

## Ordinary trades

Equal individual incidences imply equal total price. Since the two sides have equal length, all participants must be quota ties. Profile balance for equal-length multisets of ties is equivalent to balance of the parameter triples by injective affinity. If there are $r$ copies of E, the $x,y,z$ totals force respectively $r,r,hr$ copies of B,C,D. Equal lengths force $(h+1)r$ copies of A. Thus every nonempty trade has length $(h+2)r$, and the primitive profile relation is

$$
 (h+1)A+E=B+C+hD.
$$

To realize it with actual voters, in each class independently cycle through its labeled voters in order. On the winning side assign each successive coalition the next block of voters of its specified size, continuing where the previous block ended. On the losing side start again at the same first voter and do the same thing. No block exceeds the class size, so no voter repeats within a coalition. Equality of the two total block lengths in each class gives identical individual counts. This yields an ordinary trade of length $h+2=k+1$. Repetition realizes every positive multiple.

## Adding types

The following extension preserves the whole spectrum of trade lengths. It allows the number of shift-minimal winning profiles to change. The base game has no passer, meaning that no voter wins alone, because $T>d$.

Add a voter who wins alone and keep the original rule on coalitions omitting that voter. The new voter strictly outranks the old voters, whose comparisons are unchanged on coalitions without the new one. A losing coalition cannot contain the new voter. Balance therefore excludes that voter throughout every trade. Every old trade remains valid. The new game has no mandatory voter, since both the new singleton and the old grand coalition win.

Now add a mandatory voter and also require victory in the previous game. The new voter strictly outranks any previous voter, as a previous winner omitting that voter shows. Comparisons among previous voters persist by holding the new voter present. The new voter must be present throughout every trade by balance. Deleting that voter from every coalition recovers a trade, and adjoining that voter lifts any old trade. The new game has no passer. Alternating these two operations gives every larger number of types.

## Integer boxes in higher dimensions

In the four-type profile box itself the two color classes have intersecting hulls by the displayed balanced relation. Every nonempty equality of equal-length sums across the colors has length a positive multiple of $k+1$. For any fixed $d>4$ take the product with $d-4$ copies of $\{0,1\}$ and ignore those coordinates in the coloring. Projection preserves every trade and appending zeros lifts every trade. Taking $k\ge d$ contradicts the proposed implication in [Kashimura, Numata and Takemura, Conjecture 5.1](https://arxiv.org/pdf/1002.2839#page=17) in each fixed dimension $d\ge4$, even for boxes. More generally no finite length bound depending only on $d$ suffices for those dimensions.

The implication for larger dimensions also follows directly from the earlier four-type theorem by the [profile lift](PROOF.md). The positive assertion in dimension three requires a separate argument.
