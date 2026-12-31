# Sharp primary distances for one contractible circle

Use the notation of [the reduction proof](PRIMARY.md). Distance means shortest path length in the graph of square primary steps in a fixed $K_n$. Each connected component is specified by the essential and total contractible circle counts $(s,t)$, including stored circles in $t$.

**Theorem.** For $s>0$, $s\equiv n\pmod2$ and $s\le n$, the class $(s,1)$ has diameter exactly $n-s$. For positive even $n$, every class $(0,t)$ has diameter at most $n-2$. Consequently the maximum diameter of any class is $n-1$ for positive odd $n$ and $n-2$ for positive even $n$. At $n=0$ it is zero.

**Upper bounds.** For $s>0$ the bound $n-s$ follows from the square reductions in [the reduction proof](PRIMARY.md). For $s=0$ and even $n\ge2$ they also give a path of length at most $n/2-1$ from every element to the common representative. Indeed, if the rank-zero step occurs at size $r\ge4$, the number of positive-rank reductions was at most $(n-r)/2$, and one additional step suffices. If the rank-zero step occurs at size $2$, that element is already $c^{t-1}ab$ in $K_2$ and needs no step. The compatible embeddings carry this representative back to the specified one in $K_n$. Two such paths give the bound $n-2$.

**A quantity that changes by at most one in a step.** Fix $s>0,t=1$. Take the annular closure of $x$ and mark its seam, the interval along which bottom and top are identified. The left and right sides of the rectangle give the two boundary circles of the annulus. If the unique contractible circle is stored, define $w(x)=0$. Otherwise it is a visible component $C$ meeting the seam. In the universal cover, formed by stacking copies of the rectangle indexed by the integers, take a lift $\widetilde C$. It is a compact circle because $C$ is contractible. Let $b$ be the number of distinct lifted seams met by $\widetilde C$, counting each seam once however many intersections it has. Deck translations preserve this number.

Give $w(x)$ the value $+b$ if $C$ is on the left of all the essential circles, $-b$ if it is on the right of all of them, and zero if it lies between essential circles. Equivalently, the first two cases mean that respectively zero or all $s$ essential circles separate $C$ from the left boundary. They are disjoint since $s>0$. The definition is intrinsic. For a fixed matching, the circle-free rectangular diagram is unique up to isotopy fixing the boundary, and such isotopies preserve all seam incidences and the sides of essential circles.

Suppose $x=fg$ and $y=gf$. If a factor has a stored circle, both products have a stored circle and hence $w(x)=w(y)=0$. Otherwise draw the two circle-free factors in consecutive annular sectors. Their common boundary intervals give two seams, one for $x$ and one for $y$. In this combined drawing there is one contractible circle $C$. If a cut misses $C$, that product stores $C$ as a scalar. If it meets $C$, the product keeps $C$ visible. Indeed, cutting at the chosen seam and evaluating the open rectangle removes only circles disjoint from that seam, and the surviving arcs are carried to the product matching by a boundary-fixing isotopy. Thus the sign prescribed by the position of $C$ in the combined drawing applies to either cut, with magnitude zero for a missed circle.

In the universal cover the lifts of the two seams alternate. A connected lift of $C$ meets a consecutive finite block of these intervals, since any intervening interval separates the strip into two parts. The two seam types therefore occur in that block with counts differing by at most one. Using the common sign gives
$$
 |w(x)-w(y)|\le1.
$$
Here the single contractible circle assumption is important. A stored circle has no specified position in the annulus, and separate visible circles could change their widths simultaneously.

**Extremal pair.** The full-rank case $s=n$ is a singleton. For $d=(n-s)/2\ge1$, take the matching $T$ on $2d$ strings having one top hook $(1,2)$, one bottom hook $(2d-1,2d)$ and through strings from top $i$ to bottom $i-2$ for $3\le i\le2d$. Place $T$ on the left of $s$ parallel strings to form $x$ without stored circles, and reflect $x$ from left to right to form $y$.

The closure of $T$ is a single contractible circle whose lift meets exactly $d$ distinct seams. To see it, start at the top hook in copy zero. Following the two endpoints backwards through the preceding copies visits positions $2j+1,2j+2$ at seam $-j$ for $0\le j\le d-1$. The bottom hook in the next preceding copy joins the final pair. The two paths thus close in the cover, and their projections use every seam vertex of $T$ exactly once. This also works at $d=1$, when the two hooks alone form the circle.

Both $x,y$ have label $(s,1)$ and $w(x)=d,w(y)=-d$. Any path between them needs at least $2d=n-s$ steps, attaining the upper bound. Take $s=1$ for odd $n$ and $s=2$ for even $n\ge2$ to obtain the asserted maxima, including the singleton cases. $\square$

The lower-bound argument makes no assertion about the diameter of fixed classes with $t\ne1$.
