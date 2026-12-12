# Unique stable placements in three columns

**Problem and result.** Alex McDonough, Ulrich Reitebuch and Martin Skrodzki, [Combinatorial and asymptotic results on the neighborhood grid](https://doi.org/10.1016/j.dam.2025.03.028), Discrete Applied Mathematics 372 (2025), 48–64, Conjecture 5.11 and the construction immediately following it, p. 58. For every positive integer n, there is a point set with exactly one stable state on the 3 by n grid. We prove the authors' stronger conjecture that their particular construction always works. See the [source and prior work](README.md).

## The points

A stable state is a bijection from the cells of three columns and $n$ rows to the points, with $x$ strictly increasing to the right and $y$ strictly increasing upward. For $1\le i\le n$, take

$$
A_i=(i,3i-2),\qquad C_i=(2n+i,3i-1),\qquad B_i=(2n+1-i,3i).
$$

This is the authors’ permutation, labeled by increasing $y$. The three $x$ blocks are disjoint consecutive intervals covering $1,\ldots,3n$. The $y$ coordinates cover the same ranks in triples. Placing $A_i,B_i,C_i$ from left to right in row $i$ from the bottom gives a stable placement. We show it is forced.

## Two directions of reading

Fix any stable placement. Expose points in increasing y order, so each new point goes on top of its column. Otherwise a lower point in that column would have a smaller $y$ and would already have been read. The sequence of types is $(ACB)^n$. In a second reading rotate the entire grid through 180 degrees and replace both coordinates by their complements in 3n+1. This also gives a stable placement. Rename the original C points as A and the original A points as C, retaining B. The second sequence is $(BAC)^n$.

In either reading the A points form the lowest x block and increase in x, the B points form the middle block and decrease, and the C points form the highest block and increase. Three consequences will be used.

* Among points already read, precisely the A points have smaller $x$ than the incoming A or B. If its immediate left neighbor is already present, that neighbor must be an A.
* An incoming A must already have all its left neighbors present, since all future points exceed it in x.
* An incoming C exceeds all earlier points in x, so it has no occupied cell to its right in the same row.

## A quantity for a partial placement

Write L,M,R for the column heights. Let U count the A points in columns one and two whose immediate right cell is still empty. Put

$$
G=(M-L)_+ +(R-M)_+,\qquad Q=2(L-U)+G,
$$

where the positive part of x is max(x,0). Use primes for the second reading at the complementary cut, so $L'=n-R$, $M'=n-M$, $R'=n-L$ and $G'=G$.

There are $(L-M)_+ + (M-R)_+ = L-R+G$ horizontal adjacencies whose left cell has been read and whose right cell has not. For each, either the left point is A or the right point is C. Indeed a later A or B can only exceed an earlier A. The former counts toward $U$ and the latter toward $U'$ after rotation. An A-to-C crossing counts twice. Thus $U+U'\ge L-R+G$, which gives

$$
Q+Q'=2(n+L-R-U-U'+G)\le 2n.\tag{1}
$$

Here is the increment table for Q. Heights refer to the instant before insertion. Brackets are truth indicators. In the C row, a is 1 if the immediate left cell already contains A and 0 otherwise. Each entry applies only to possible insertions.

| Type | Left | Middle | Right |
|---|---:|---:|---:|
| A | [M>L] | [R>M] | 2 |
| B | 2−[M>L] | 1+[L>M]−[R>M] | 1+[M>R] |
| C | 2 | [L≤M]+2a | [M≤R]+2a |

For example, a middle insertion changes $G$ by $[M\ge L]-[R>M]$. An A there always uses up a counted A on the left and creates a new counted A exactly when R≤M. A B there uses up a counted A exactly when L>M. An incoming C there requires $R\le M$. More generally, for any insertion subtract from U the indicator that the immediate left neighbor is A, then add one if the new point is A with an existing but unoccupied right cell. This gives the whole table. All increments are nonnegative.

## The reverse reading gives a bound

In the reverse reading of this same completed grid, we claim $Q'\ge 2j$ after $j$ triples BAC. Each BAC triple either gains at least two or gains exactly one from an odd value. Indeed, once this local assertion is proved, an odd starting value of at least $2j$ is at least $2j+1$, so the next value is at least $2(j+1)$ in both cases. The initial value is zero. For this local verification omit primes.

If B gains zero it went in the middle with L≤M<R. Afterward L<M≤R. The A must go left and gains 1. Then L≤M≤R still holds, so C gains at least 1. Thus a gain below 2 requires increments 1,0,0 in that order.

* If B went left, initially L<M. The zero gain of A requires L+1≥M, so M=L+1. If $R>M$, A must go left to gain zero, and C cannot gain zero because the right column remains taller than the middle. In the middle, C would have an occupied right neighbor. On the right it gains 1 and on the left it gains 2. Hence R≤M and initially G=1.
* If B went in the middle, its gain of 1 means either L≤M and R≤M, or L>M and R>M. The first alternative leaves the middle taller than the left so A cannot gain zero. In the second, if R>M+1, A must go left to gain zero and C cannot gain zero by the same right-neighbor argument. Thus R=M+1 and initially G=1.
* If B went right, initially R≥M, and afterward R>M. A must go left to gain zero and C again cannot gain zero.

These are all possibilities. In each exceptional case G=1, hence Q is odd. This proves the claim by induction. Taking j=n−k in (1) now gives

$$
Q\le 2k\qquad\text{after } k \text{ forward triples } ACB\quad(0\le k\le n).\tag{2}
$$

## A deviation would leave the right column permanently ahead

Start a forward triple with equal heights k. A must go left. The possibilities below list the destinations in A,C,B order and the gain from the table. Including a locally possible choice which later proves impossible does no harm.

| Destinations | Gain |
|---|---:|
| L,L,L | 4 |
| L,L,M | 4 |
| L,L,R | 3 |
| L,M,L | 4 |
| L,M,M | 3 |
| L,R,L | 3 |
| L,R,M | 2 |
| L,R,R | 2 |

The missing L,M,R would put B to the right of C. At equal heights $U=G=0$, so initially $Q=2k$. Applying (2) at $k+1$ permits only the last two choices. The first of these completes the intended row. The second gives heights $(k+1,k,k+2)$. Writing $k$ now for the number of triples already read, this means

$$
Q=2k,\qquad R>k,\qquad L\le k,\qquad M\le k.\tag{3}
$$

We prove that (3) persists through every remaining triple. A cannot go right because M<R. If A goes middle it requires L>M, so the middle height after A is at most k in either case. Consequently C cannot go middle. If C goes left, it gains 2 and leaves the left taller than the middle (its new row could have no occupied right neighbor). Then B gains at least 1, contrary to (2). Thus C goes right and gains 1, taking R above k+1.

If A gained 1, the triple has already gained at least 2. If A gained zero it went left with L≥M before insertion, so the left is now taller than the middle and B gains at least 1. In both cases (2) forces equality. The middle height ends at most k+1. The left could exceed k+1 only if it started at k and received both A and B. But B on that left column would gain 2 in addition to C's 1. This proves (3) at k+1.

At k=n the right column cannot exceed n. Thus (3) never arises, and every triple fills the intended row. The stable placement is unique, proving $\mathcal U(3,n)>0$ for every $n\ge1$. ∎
