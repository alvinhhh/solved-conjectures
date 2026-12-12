# Maximizers of the two-dimensional neighborhood grid

**Problem.** Alex McDonough, Ulrich Reitebuch and Martin Skrodzki, [Combinatorial and asymptotic results on the neighborhood grid](https://doi.org/10.1016/j.dam.2025.03.028), Discrete Applied Mathematics 372 (2025), 48–64, Conjecture 6.15, p. 63. See the [source and prior work](README.md).

**Theorem.** For all integers $w,h>1$ with $N=wh>4$, the number of point sets maximizing the number of stable placements on a grid of w columns and h rows is exactly $2F_{N+1}$, with $F_1=F_2=1$. More precisely, normalize the points to $(i,p(i))$ for $1\le i\le N$ and a permutation $p$, as in the paper. The maximizers are exactly the permutations obtained from the increasing or decreasing permutation by disjoint swaps of neighboring positions.

A stable placement uses every point once, with x increasing to the right and y increasing upward. Call $i$ the label and write $i\prec j$ when $p(i)<p(j)$.

## Equality in column sorting

For any stable placement, sorting each column by label produces an array increasing in both directions. Indeed, at every threshold t, the rows with right-column label at most t are a subset of those with left-column label at most t for each adjacent pair. Thus the sorted order statistics are strictly increasing to the right. Column sets determine the original placement uniquely by sorting each column by y. This is the injection of Theorem 6.2. The identity realizes every increasing array. For any maximizing permutation, the injection between these finite sets must therefore be onto. This gives a useful property.

*For every increasing array of labels, sorting its columns by y gives a stable placement.*

If two adjacent columns contain equal numbers of labels at most t, the two sets of rows at or below this label threshold **coincide** in the resulting placement, by the same subset argument. We call this the balanced cut observation. The rows need not be contiguous.

## Restriction to six labels

We may suppose h ≥ 3. Transposing the grid and swapping coordinates replaces p by its inverse and preserves both the count and the proposed class (reflection of a disjoint set of adjacent pairs gives another such set).

For each c = 0,...,w−2, use columns c+1 and c+2 for the consecutive interval of labels $ch+1,\ldots,(c+2)h$. Fill earlier and later columns in ordinary column order with the smaller and larger labels respectively. Within this interval take any six consecutive labels starting at $ch+2r+1$, where $0\le r\le h-3$. Put any increasing two-column, three-row array of these six in the chosen columns, with r successive pairs below it and the remaining successive pairs above it, smaller label on the left in each pair. This is an increasing array of the whole rectangle.

Sort by y. The cuts immediately before and after the six labels are balanced in the chosen columns. Subtracting their equal row sets shows that the six labels occupy the same three rows on both sides. Keeping only those rows and those columns therefore gives the y-sorted placement of our chosen small array, with all row inequalities intact. Thus the relative y order on the six labels has the maximizer property for the 2 by 3 rectangle.

## Six-label lemma, without computation

Relabel in increasing x order as 1 through 6. Use the increasing array with left column 135 and right column 246, writing columns bottom to top. Balanced cuts after 2 and 4 imply that the pairs A=(1,2), B=(3,4), C=(5,6) each share a row after sorting by y. Hence the odd and even members give the same ordering of A,B,C.

Complementing the $y$ ranks and reflecting the rows vertically reverses the order of the three pairs. Independently, complementing the $x$ ranks and reflecting the columns horizontally exchanges A and C. Each operation gives a bijection of stable states, so it preserves maximality. The six possible orders now reduce to two cases. The order ABC accounts for ABC and CBA. The order ACB accounts for ACB, BCA, CAB and BAC.

* Suppose A,C,B occur in that order from bottom to top. Thus 1 ≺ 5 ≺ 3 and 2 ≺ 6 ≺ 4. Use columns 125 and 346. Pair C must share a row by the balanced cut after 4. In the left column 5 is above 1, and in the right column 6 is below 4, so both are in the middle row. Hence 5 ≺ 2 and 3 ≺ 6. Next use columns 134 and 256. Pair A must share a row by the cut after 2. But 1 ≺ 5 ≺ 2 ≺ 6 ≺ 4 and 1 ≺ 3 make 1 bottom and 2 middle. This is impossible.
* Suppose A,B,C occur in that order. Then 1 ≺ 3 ≺ 5 and 2 ≺ 4 ≺ 6. In columns 125 and 346, matching the ranks of 5 and 6 says that 2 ≺ 5 if and only if 3 ≺ 6. Both cannot fail, as that would give 5 ≺ 2 ≺ 6 ≺ 3 ≺ 5. In columns 134 and 256, matching the ranks of 1 and 2 likewise says 1 ≺ 4 if and only if 2 ≺ 5. Thus all comparisons at label distance at least two hold in increasing order (including 1 ≺ 6 by transitivity).

Consequently every six-label window has a single orientation on all comparisons at distance at least two. This also follows from the authors' finite count on p. 63 and their lower bound. The [exact check](verify.py) also verifies the six-label statement by enumeration.

## Gluing and counting

Within each two-column interval, successive windows overlap in four labels. Between consecutive two-column intervals, the last and first windows may overlap by fewer than three labels if h is large. Instead first glue **within** each interval, and then glue the whole intervals, whose overlap has h ≥ 3 labels.

In either gluing step the orientations agree because an overlap of at least three consecutive labels contains a comparison of distance two. For intervals $[a,b]$ and $[c,d]$ with $a\le c\le b\le d$ and $b-c\ge2$, a comparison not already covered has $i<c$ and $j>b$. The intermediate label c+1 is at distance at least two from each, so transitivity gives the comparison. This proves the claim on the union and ultimately on all N labels.

Reverse y if needed. The only possible inversions are now between neighboring labels, and no two inversions can share a label by transitivity. These inversions specify precisely a disjoint collection of adjacent swaps from the identity. Conversely each such permutation is a maximizer by Lemmas 6.10–6.12 of the paper. Directly, when swapping successive y ranks of neighboring labels, interchange their cells if in the same column and otherwise keep them in place. When the cells are in distinct columns, the two consecutive ranks cross no third rank in either column. When the cells are in the same column, swapping them leaves the vertical rank order unchanged and crosses no third label in either row. This operation is invertible. Reversing all y ranks and reversing the rows is also a bijection.

The collections of swaps satisfy the Fibonacci recurrence by leaving the first position single or pairing it with the second. The empty and one-position counts are both 1. The two orientations are disjoint because labels 1 and 3 have opposite comparisons. This gives $2F_{N+1}$, as conjectured. ∎
