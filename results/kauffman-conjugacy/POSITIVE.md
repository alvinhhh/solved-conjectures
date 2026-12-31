# Diameter at positive stable rank in the Motzkin monoid

Use square primary edges $fg\sim gf$, with disconnected middle components erased. Write $s$ for stable rank and $N=n-s$. At $s>0$ the diameter is
$$
\boxed{
\begin{cases}
N,&s=1,\\
N+\max(0,\lfloor N/4\rfloor-1),&s\ge 2.
\end{cases}}
$$
In particular the bound $n-s$ first fails at $s=2,n=10$, where the diameter is nine. The obstruction is a shift between two essential circles at one endpoint and a folded pair of essential circles at the other.

## Common facts

Compose by stacking, left factor on top. Let $D$ be a diagram on $m$ points of rank $r$. Separate its two rows at the propagating edges to write $D=uv$, where $u:m\to r$ and $v:r\to m$ are the two halves of full possible rank. Its compression $D'=vu$ is on $r$ points. For $j\ge0$, $D^{j+1}=u(D')^jv$ has rank equal to that of $(D')^j$, as the two halves merely attach distinct through edges to the inner rectangle. Thus stable rank is unchanged. Iterate until the object has size $s$, when the diagram is $1_s$, and thereafter use identity factors. At each proper step the size decreases by the rank defect $m-r$. These defects are nonincreasing, since at least $2r-m$ through positions coincide at the interface of $vu$.

For all sizes $m\le n$ let $P_m:n\to m$ retain the first $m$ points and leave the rest single, and let $Q_m:m\to n$ be its reflection. Then $Q_mP_m=1_m$. Any rectangular swap $FG\leftrightarrow GF$ between sizes $m,l\le n$ gives a square step between the fixed embeddings $P_mFGQ_m$ and $P_lGFQ_l$ by swapping $P_mFQ_l$ and $P_lGQ_m$. Repetitions may be discarded.

Close the diagram in an annulus and lift to the infinite vertical stack, with coordinate increasing downwards and unit deck translation $\tau$. At a singleton allow a short stub ending in the interior, so even an isolated seam vertex is represented by a compact arc. Smooth curves across seams with transverse crossings. A simple essential circle in an annulus winds once up to orientation, so each gives one proper line in the cover, oriented in the direction of $\tau$. Other components have compact lifts projecting injectively. The number of essential circles equals stable rank. Indeed, in a sufficiently tall stack the compact lifts cannot span the stack, as there are finitely many up to translation. On each essential line the drop in vertical coordinate in the forward orientation is bounded by periodicity. Between the boundary seams of any taller stack there is exactly one passage along that line, since the two ends go to opposite infinities and two forward passages would require a reverse passage.

For an edge $fg\sim gf$, use two sectors with seams $A_i$ at height $i$ and $B_i$ at $i+1/2$. Evaluation at cut $A$ preserves the incidence and connectivity of all $A$ vertices in the cover. In each rectangle between consecutive $A$ seams, paths joining two boundary vertices become matching edges, paths going from a single boundary vertex to a free end become stubs, and components missing both boundaries disappear. Thus essential lines persist with their ordered seam hits and left-to-right order unchanged. Each finite lifted component meeting $A$ is represented with precisely the same $A$ hits. The correspondences reverse by expanding each edge or stub. The same statements hold at $B$ and for rectangular swaps. All these data are well defined up to translation, so successive swaps need no common drawing beyond each individual edge.

## Upper bound

For diagrams $X,Y$ of stable rank $s$, write $X_i,Y_i$ for their successive compressions, $d_X,d_Y$ for their numbers of proper steps, and $a,b$ for their respective numbers of initial defects at least two. Exchange $X,Y$ if necessary so that $a\le b$. We have
$$
d_X\le N-a,\qquad d_Y\le N-b.
$$
At $X_a$ either the identity has been reached or the defect is one. In the latter case there is one singleton in each row and no hook. The increasing bijection of the remaining positions fixes everything outside the interval between the two missing positions, and on this interval is a one-position shift, in one of the two directions. An interval of size one is an isolated point. Compression shortens this shift by one, leaving the fixed strings unchanged. Thus $X_a$ has $s$ straight strings with a shift of size $p=d_X-a$ inserted into one of their $s+1$ gaps, including the two exterior gaps. If $p=0$ take any gap.

For an exterior gap set $c=0$. For an interior gap let $c$ be the number of initial defects at least four in the compressions of $Y$, so $c\le\lfloor N/4\rfloor$. At $Y_c$ there is at most one top hook, hence at most one essential circle that is not a straight fixed string. In fact, without a top hook on a given essential circle, starting along one of its forward through edges leads only to further forward through edges. The circle winds once, hence uses just one fixed edge. Therefore at least one boundary of the chosen interior gap is fixed.

For each $Y_{c+j}$ we have a place to insert a separate diagram, immediately beside this chosen fixed string on the gap side, or at the appropriate outside edge in the exterior case. A fixed string separates the diagram into independent left and right parts by noncrossing. Its two halves still form a fixed string in the compression, with its index renumbered by through order. In particular these insertion positions are compatible with the two halves of every compression in this tail. At $1_s$ the insertion is in exactly the required gap.

Put $\epsilon=1$ if $c>0$, zero otherwise, and set
$$
t=\max(0,p-\epsilon,d_Y-c).
$$
For $i=0,\ldots,t$ put $j=t-i$. Form $Z_i$ by inserting the shift of size $\max(0,p-i)$ into $Y_{c+j}$ at the chosen place. Thus $Z_0=X_a$. All sizes are at most $n$. For $j>d_Y-c$ this follows from $p\le N$. Otherwise $Y_{c+j}$ has size at most $n-4c-j$, while the inserted size is at most $j+\epsilon$.

Each $Z_i\leftrightarrow Z_{i+1}$ is a rectangular swap. Indeed, write $Y_{c+j-1}=uv$ and $Y_{c+j}=vu$ for the corresponding halves, and write the current shift as $hk$ with next shift $kh$, using the empty identity when exhausted. Insert $h$ into $v$ and $k$ into $u$ at the compatible positions just described. Juxtaposition on the two sides of the fixed string, or at the exterior, gives products $Z_i,Z_{i+1}$.

At $Z_t$ the shift is empty or is a single isolated point. In the latter case $c>0$, and one can reach $Z_t$ from $Y_{c-1}$ directly in one step. In the two halves for $Y_{c-1}=uv$, add a singleton to the bottom row of $u$ and the top row of $v$ at the desired insertion position. Their product still equals $Y_{c-1}$, while the reversed product adds the desired isolated point to $Y_c$. Thus the $c$ steps from $Y$ suffice in either case. After embedding, the total cost is at most
$$
a+c+t=\max(d_X+c-\epsilon,\ a+d_Y)
\le N+\max(0,c-1).
$$
For $s=1$ every gap is exterior. This proves both upper bounds.

## Lower bound by separation in a strip

Fix the gap between two consecutive essential lines $E_1,E_2$. For the exterior gap on the left use the left wall for $E_1$ and the leftmost essential line for $E_2$. Write $G$ for the closed strip between them. A **transversal** of a cut is an interval on a lifted seam with endpoints on different sides of $G$ and interior in the open strip. Ignore finite components in selecting these intervals. There is always at least one on each seam, since a seam goes from the left boundary of the whole picture to the right. Transversals of either or both cuts are disjoint and totally ordered along $E_1$, equivalently along $E_2$, by separation in the strip. The order is preserved by $\tau$, with $T<\tau T$. Indeed, interchanged endpoint order would force an intersection. Each transversal separates the two ends of the strip. These intervals and their order are unchanged on evaluation at their cut, since their endpoints and the order along each line are preserved. A finite component hitting a transversal of the retained cut stays in the same gap under evaluation and expansion, since the essential lines separate the gaps.

**Propagation from a shift.** Suppose a compact lift $C$ meets $h$ distinct translates of some $A$ transversal $T$. Then it meets at least $h-1$ distinct translates of every $B$ transversal $U$. Indeed, exactly one translate of $U$ lies between $T$ and $\tau T$, and similarly for each successive pair of translates of $T$. Each intermediate transversal separates the earlier from the later. Use connectedness between the first and last hits of $C$. If $h\ge2$ the component survives evaluation at $B$ and can be expanded in the next swap with these same hits.

Start with a one-position shift of size $N>0$ in a gap of $s$ fixed strings. Its finite path runs through all $N$ positions on consecutive seams, so a compact lift meets $N$ translates of the unique transversal orbit in that gap. At $r<N$ steps there is still one compact lift meeting at least $N-r$ translates of every transversal of the gap. Taking the left exterior gap and a target with all $N$ isolated points in the right exterior gap proves a lower bound of $N$ for every $s>0$.

**Propagation from a fold.** Suppose the other endpoint has no finite component in the chosen gap and has transversals
$$
 T_0<T_1<\cdots<T_k<\tau T_0
$$
on seams of successive increasing indices $a,a+1,\ldots,a+k$. In the preceding cut we can pick $k$ transversals, one strictly between each pair $T_i,T_{i+1}$ and lying on the seam halfway between their heights. Indeed, the pair bounds a compact quadrilateral together with the intervening subarcs of $E_1,E_2$. The halfway seam meets the subarc of $E_1$ an odd number of times because its endpoints are at heights on opposite sides. It misses both horizontal sides of the quadrilateral and can cut out several separate arcs, all ending on the two remaining sides. Arcs returning to $E_1$ account for an even number of these endpoints, so at least one arc joins opposite sides. This proves the choice, and the selected block again has consecutive increasing indices within one period.

Given a path of length $L\ge k$, iterate the choice backwards for $k$ steps to leave a single marked transversal $T$. Use the same seam numbering on a shared cut of consecutive drawings, translating the blocks by whole periods as necessary. At the cut with a single mark no compact lift can hit both $T$ and $\tau T$. To see this, go forward using the chosen blocks. For a block with first and last marks $F,H$, track hits on $H$ and $\tau F$. In the next, longer block with extremes $F',H'$, the interleaving gives
$$
 H<H'<\tau F'<\tau F.
$$
Thus connectedness forces hits on $H'$ and $\tau F'$, and evaluation preserves both on the same compact lift. At the endpoint this contradicts the absence of finite components in the gap. Two nonconsecutive translates of $T$ would also force two consecutive ones by separation. Consequently a path starting at the size $N$ shift must have $L-k\ge N-1$, as soon as $L\ge k$.

## Realizing the fold

Let $s\ge2$, $k=\lfloor N/4\rfloor\ge1$, and use the gap between the first two essential lines. Take $X$ to be the shift of size $N$ in this gap. On $2k+1$ points use the top hook $(1,2)$, bottom hook $(2k,2k+1)$ and through edges $j\mapsto j-2$ for $3\le j\le2k+1$. Replace each strand by two close parallel strands, each point by two adjacent points. Append $s-2$ fixed strings and $N-4k$ isolated points on the right to form $Y$.

The original closure has one essential circle. From position $1$ on seam zero it goes to $2$ on that seam, then visits $2j$ on seam $1-j$ for $2\le j\le k$, follows the bottom hook to $2k+1$ there, and continues via odd positions to $1$ on seam one. This accounts for all positions modulo translation. The cable thus has two parallel essential circles bounding a narrow strip with no finite component. The intervals between the two copies of the odd positions $2k+1,2k-1,\ldots,1$ are ordered transversals on successive seams $1-k,2-k,\ldots,1$. They lie within one period because the remaining even positions occur before the next copy of $2k+1$.

Propagation from $X$ alone gives $L\ge N\ge k$. Propagation from the fold then gives $L\ge N+k-1$, as required. The case $N=0$ consists only of the identity.
