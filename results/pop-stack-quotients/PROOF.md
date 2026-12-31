# A lattice quotient can increase the longest pop-stack orbit

For a finite lattice $K$, let $P_K(x)$ be the meet of $x$ and its lower
covers. Let $M(K)$ denote the maximum number of distinct elements in a
forward orbit, counting the starting point and the eventual bottom.

[Barnard, Defant and Hanson, Question 10.5](https://arxiv.org/html/2312.03959v1#S10.SS2)
ask whether a lattice quotient $L\to Q$ always has $M(Q)\le M(L)$.
See also [Question 3 of the FPSAC paper](https://www.mat.univie.ac.at/~slc/wpapers/FPSAC2024/30.pdf#page=11).
Here a quotient is given by a surjection preserving both binary lattice operations.

**No.** We give a ten-element domain with $M(L)=4$ and an eight-element
quotient with $M(Q)=5$. This proves the negative answer. We then show
that four is the smallest domain maximum allowing an increase, and already
at four there is no upper bound on the quotient maximum.

## Define the two posets by all lower covers

Read the rows from top to bottom for the indexing of $Q$ in the formal proof.

| Element | Elements immediately below it |
|---|---|
| 0 | none |
| a | 0 |
| b | a |
| c | 0 |
| d | b,c |
| e | b |
| f | d,e |
| 1 | f |

The ten elements of $L$ are indexed in the following order.

| Element | Elements immediately below it |
|---|---|
| 0 | none |
| a | 0 |
| b | a |
| c | 0 |
| d0 | b,c |
| d1 | d0 |
| e | b |
| f0 | d0,e |
| f1 | d1,f0 |
| 1 | f1 |

In both cases the order is the reflexive transitive closure of exactly these covers. The map will collapse the doubled interval $[d,f]$. The reason the orbit grows is visible at $f_1$. Its two lower covers meet at $d_0$, which pops straight to the bottom. In the quotient, $f$ pops to $b$, one step farther from the bottom.

## Both posets are lattices

For comparable elements the smaller is their meet and the larger is their join. The following tables list every unordered incomparable pair and its unique greatest lower bound and least upper bound, as read from the cover lists.

For Q:

| Pair | Meet | Join |
|---|---|---|
| a,c | 0 | d |
| b,c | 0 | d |
| c,e | 0 | f |
| d,e | b | f |

For L:

| Pair | Meet | Join |
|---|---|---|
| a,c | 0 | d0 |
| b,c | 0 | d0 |
| c,e | 0 | f0 |
| d0,e | b | f0 |
| d1,e | b | f1 |
| d1,f0 | d0 | f1 |

There are no other incomparable pairs. Thus every pair in both posets has a meet and a join.

## The quotient map

Define pi:L→Q by

    pi(d0)=pi(d1)=d,
    pi(f0)=pi(f1)=f,

and let pi fix 0,a,b,c,e,1. This is surjective. Each cover of L maps either to a cover of Q or to equality, so pi is order-preserving. It therefore preserves meet and join on every comparable pair.

For the six incomparable pairs of L, apply pi to the three columns in the L table. The first five rows become the corresponding Q incomparable-pair rows, with the d,e row appearing twice. The last row becomes

    (d,f), meet d, join f,

which is the correct comparable-pair calculation in Q. Hence pi preserves both meet and join on every pair. Its kernel is a lattice congruence with precisely two nonsingleton classes {d0,d1} and {f0,f1}. Therefore Q is a lattice quotient of L in the full source sense.

## Compute the pop maps and every orbit size

The cover lists and the meet tables give:

| Q element x | pop_Q(x) | Orbit size |
|---|---|---|
| 0 | 0 | 1 |
| a | 0 | 2 |
| b | a | 3 |
| c | 0 | 2 |
| d | 0 | 2 |
| e | b | 4 |
| f | b | 4 |
| 1 | f | 5 |

| L element x | pop_L(x) | Orbit size |
|---|---|---|
| 0 | 0 | 1 |
| a | 0 | 2 |
| b | a | 3 |
| c | 0 | 2 |
| d0 | 0 | 2 |
| d1 | d0 | 3 |
| e | b | 4 |
| f0 | b | 4 |
| f1 | d0 | 3 |
| 1 | f1 | 4 |

In particular, the top orbits are

    Q: 1 → f → b → a → 0 → 0,
    L: 1 → f1 → d0 → 0 → 0.

All elements of L are in the table, so no larger orbit is missed. Consequently

    max_{x in L}|O_L(x)|=4 < 5=max_{y in Q}|O_Q(y)|.

## Arbitrarily large gaps

Take the two-element chain as both initial lattices and the identity as the initial quotient. At each step write $t$ for the old top of either lattice and $0$ for its bottom. Keep the old lattice unchanged and adjoin a new atom $c$ covering $0$. In the quotient add three more elements with lower covers

$$
d\colon\{t,c\},\qquad e\colon\{t\},\qquad f\colon\{d,e\}.
$$

In the domain add five more with lower covers

$$
d_0\colon\{t,c\},\quad d_1\colon\{d_0\},\quad e\colon\{t\},\quad
f_0\colon\{d_0,e\},\quad f_1\colon\{d_1,f_0\}.
$$

List only these new covers each time. Extend the map by $c\mapsto c$, $e\mapsto e$, $d_i\mapsto d$, $f_i\mapsto f$. It still takes top to top and has singleton bottom fiber.

Indeed, old elements keep their old meets and joins since every new element except $c$ lies above the old top and $c$ lies above only the bottom among old elements. The only incomparable old/new pairs are $x,c$ with old $x\ne0$. Their meet is $0$ and their join is $d_0$ or $d$, as appropriate. This pair projects to one of the same kind because only the old bottom maps to bottom. The incomparable new pairs are exactly $c,e$ and $d,e$ in the quotient, and $c,e$, $d_0,e$, $d_1,e$, $d_1,f_0$ in the domain. Their meets and joins are precisely those of the finite tables above with $b$ replaced by $t$. Thus both orders are lattices and the map preserves meets and joins. Comparable pairs are immediate by the covers. This proves the induction step.

Old orbits do not change. Each new quotient top $f$ pops to the previous top $t$, as does $e$, while $d,c$ pop to $0$. Hence the quotient maximum after $k$ steps is $k+2$, attained at the top.

In the domain each new top $f_1$ pops to $d_0$ and then to $0$. So does $d_1$, and $c$ pops to $0$. The only other new elements are $e$ and $f_0$, both popping to $t$. The old top has orbit size at most three, so every domain orbit has at most four elements, with equality from step two on.

Thus for every $k\ge2$ a lattice with $6k+2$ elements and maximum orbit size four maps onto one with $4k+2$ elements and maximum orbit size $k+2$. Each fiber still has size at most two. Even a bound depending only on the domain maximum is impossible.

## Why four is the threshold

Let $\pi:L\to Q$ be any surjective homomorphism of finite lattices. For every $x\in L$,

$$
 \pi(P_L(x))\ge P_Q(\pi x),
$$

with equality when $x$ is the least element of its fiber. Such an element exists because the fiber is closed under finite nonempty meets.

Indeed, each lower cover $y\lessdot x$ maps to equality or to a lower cover of $\pi x$. An element strictly between the images would have a lift $z$, and $y\vee(z\wedge x)$ would then lie strictly between $y$ and $x$. Taking meets proves the inequality. For equality let $x$ be least in its fiber. For each $q\lessdot\pi x$, take a lift $z$ of $q$ and choose a lower cover $y$ of $x$ above or equal to $z\wedge x<x$. Then $q\le\pi y<\pi x$ by minimality, so $\pi y=q$. Thus all quotient lower covers occur.

Now take any $q\in Q$ and its least lift $x$. The first step is exact, so applying the inequality at the second step gives

$$
 P_Q^2(q)=P_Q(\pi(P_L(x)))\le \pi(P_L^2(x)).
$$

If $M(L)\le3$, the right side is zero because pop strictly decreases every nonzero element and $\pi(0)=0$. Hence $M(Q)\le3$. If $M(L)\le2$, first-step equality already gives $P_Q(q)=0$, and a singleton domain has a singleton quotient. This establishes optimality without assuming that pop is order-preserving.
