# A growing gap on finite sets

For maps on an infinite set the least positive shift lag equals the least positive number of primary steps in the same full transformation monoid. The [interpolation theorem](LAG.md) explains why the sizes of the intermediate sets matter. On finite sets the difference between these two minima can be arbitrarily large, even for two rooted trees. The same examples with the root as the distinguished point work for partial maps.

**Theorem.** For every positive integer $k$ and even integer $q\ge4$ there are two full transformations of a common finite set with least shift lag $2k$ and least number of primary steps on that set
$$
                   2k+\left\lceil \frac{(q-2)k}{2(q-1)}\right\rceil .
$$
In particular the ratio of the second minimum to the first can approach $5/4$. This ratio concerns this family. A [different family](SHARP.md) attains the universal upper bound.

## The two trees

Index $q^2$ labels by cells $p=(j,l)$ of a square array, $1\le j,l\le q$. Colour a cell black if $j+l$ is even, and white otherwise. Choose distinct integers $D_p\ge6k$ spaced by at least $4k$. For example one can take $6k+4k(q(j-1)+l-1)$. Define the two leaf depths by
$$
  (A_p,B_p)=
  \begin{cases}
      (D_p,D_p-k)&p\text{ black},\\
      (D_p-k,D_p)&p\text{ white}.
  \end{cases}
$$
In $X$ build one stem per row. Each stem has depths $1,\ldots,k$ and they share only the root at depth zero. For each cell extend its row stem by a private path up to depth $A_p$. In $Y$ do the same using column stems and depths $B_p$. The maps $a,b$ fix the respective roots and otherwise move one step towards the root. Write $x_{p,d}$ and $y_{p,d}$ for the vertices at depth $d$ on the two paths of label $p$. Use depth zero for every nonpositive subscript $d$.

The common number of vertices is
$$
             n=1+qk+\sum_p D_p-\tfrac32q^2 k .
$$
Use any identifications with the prescribed $n$-element set. Sending every point to the opposite path with the same label and depth reduced by $k$ in both directions gives a lag-$2k$ pair. This is well-defined on common stems because they go to the root. The leaf depth differences are exactly $k$, and advancing along either path commutes with reducing depth.

## Rigidity of every short lag pair

Let $g:X\to Y$ and $h:Y\to X$ be any lag-$m$ pair with $1\le m<3k$. The roots must map to each other since they are the unique fixed points. Depth cannot increase under either map. For a leaf of depth $A_p$, its $g$-image has depth at least $A_p-m$, by $gh=a^m$. This exceeds $k$, so the image lies on a unique private path in $Y$.

Two different leaves cannot use the same target path. Otherwise their images are comparable along it, and applying $h$ gives comparable points, whereas their $a^m$ images still lie on distinct private paths. Thus the $q^2$ paths are permuted. A path with smaller $D$ cannot receive the image of the leaf of label $p$. Indeed its depth is at most $D_p-4k$, while the necessary depth is at least $A_p-m>D_p-4k$. The permutation then has to be the identity by ordering the $D_p$. The same applies to $h$.

For $m<3k$ the two maps are consequently of the form
$$
       x_{p,d}g=y_{p,d-u_p},\qquad y_{p,d}h=x_{p,d-v_p}.
$$
Indeed the images of the leaves determine the images of their successive ancestors. For each row the vertex at depth $k$ must map into every column stem, hence to the root. The dual assertion holds for columns. Thus $u_p,v_p\ge k$ and the round trip at a leaf gives $u_p+v_p=m$. In particular the least lag is $2k$.

## A lower bound for a fixed carrier

It remains to test lengths $m=2k+t$ with $0\le t<k$. By [minimality in the interpolation theorem](LAG.md) every ladder with the given composites has at stage $k$ at least as many vertices as
$$
   Z_k=\{(xa^k,xg):x\in X\}\cup\{(yh,yb^{k+t}):y\in Y\}.
$$
There is the pair of roots. For each black $p$ the first image contains $D_p-u_p$ pairs with both depths positive. For each white $p$ the second contains $D_p-k-t$ such pairs. These counts add. Whenever both coordinates have positive depth they identify the row and the column, even when they are both in stems.

In addition, for row $j$ the black cells yield at least
$\max_{p\text{ black in row }j}(u_p-k)$ pairs with only the first depth positive. These are initial segments of that row stem paired with the other root. If $\delta_p=u_p-k\in[0,t]$, then on the $q/2$ black cells of any row,
$$
                  \sum\delta_p-\max\delta_p\le(q/2-1)t .
$$
Combining the three counts gives
$$
 |Z_k|\ \ge\ H(t):=1+\sum_p D_p-q^2(k+t)+qt.
$$
The condition $H(t)\le n$ is equivalent to $t\ge (q-2)k/(2(q-1))$. This gives the required lower bound for all shorter candidate lengths.

## Matching construction

For any $0\le t\le k$, choose $(u_p,v_p)=(k+t,k)$ at black cells and $(k,k+t)$ at white cells. The depth formulas define maps, since each loss is at least $k$, and they give the required lag $m=2k+t$.

We compute the sizes of the [canonical carriers](LAG.md) $Z_i$. For a fixed cell the first set of pairs is obtained by running $d$ up to $A_p$ with depth coordinates $(d-i,d-u_p)$, truncated below at zero. The second has depths $(d-v_p,d-m+i)$ up to $B_p$. Where both depths are positive the two lists run along the same diagonal, starting at the same first positive pair since $u_p+v_p=m$. Thus the number of pairs with both coordinates positive at that cell is the larger of
$$
             A_p-\max(i,u_p),\qquad B_p-\max(v_p,m-i).
$$
The depth range on the first axis, where only the first coordinate is positive, is $1,\ldots,(u_p-i)_+$. The second axis has the symmetric range $1,\ldots,(i-u_p)_+$, where $r_+=\max(r,0)$. All ranges occur in full since the paths are long enough. When adding up axis contributions, count common stem vertices only once.

* For $k\le i\le k+t$ the positive count is $D_p-k-t$ at every cell. The first axis contributes $k+t-i$ points per row and the second $i-k$ per column. Thus $|Z_i|=H(t)$.
* For $t\le i\le k$ the counts at black and white cells are respectively $D_p-k-t$ and $D_p-2k-t+i$. Only the first axis occurs, with $k+t-i$ points per row. Hence $|Z_i|=H(t)-(q^2/2-q)(k-i)$.
* For $0\le i\le t$ the counts at black and white cells are respectively $D_p-k-t$ and $D_p-2k$. The first axis contains all $qk$ stem points and a further $t-i$ private points at each black cell. The second axis is empty. This gives $|Z_i|=n-q^2 i/2$.

The remaining sizes are obtained by reversing time and interchanging colours, rows and columns. The calculation uses just the sum of all $D_p$ and the equal numbers of the two colours in each row and column. Thus the maximum size is exactly $\max(n,H(t))$. At the stated ceiling all sizes are at most $n$. By enlargement in the interpolation theorem a ladder on the fixed set exists. This finishes the proof, including $k=1$ where the ceiling is one.

For instance $q=4,k=1$ with the indicated depths gives $n=557$. The least lag is two and its intermediate size is at least $H(0)=561$. Three steps on 557 points suffice. If both roots are used as distinguished points, all formulas preserve them, yielding the same two minima for partial maps on 556 points.
