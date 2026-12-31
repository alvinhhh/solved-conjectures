# The sharp cost of keeping the carrier fixed

For transformations $a,b$ of a common nonempty finite set, let $\lambda$ be their least **positive** shift lag and $d$ their least positive number of primary steps, each in the same full transformation monoid. We use the [lag equations and ladder convention](LAG.md). The analogous quantities in the partial transformation monoid use a common extra fixed point, which every arrow must preserve.

**Theorem.** If a lag exists then
$$
                    \lambda\le d\le\lambda+\lfloor\lambda/2\rfloor .
$$
For **each** positive integer $m$ there are two rooted trees with $\lambda=m$ and $d=m+\lfloor m/2\rfloor$. The upper bound and the sharpness assertion both hold for full and partial transformations.

## One direction of padding always works

Let $g,h$ be any lag-$m$ pair on sets $X,Y$ of the same finite size $n$. Include the distinguished point in $n$ if applicable. For $0\le i\le m$ write
$$
 A_i=\{(xa^i,xg):x\in X\},\quad
 B_i=\{(yh,yb^{m-i}):y\in Y\},\quad I_i=A_i\cap B_i.
$$
Write $c$ for the diagonal action $(s,t)c=(sa,tb)$. Both $A_i$ and $B_i$ are closed under $c$, and
$$
                  A_i c^{m-i}\subseteq B_i,\qquad B_i c^i\subseteq A_i.
$$
For the first inclusion take $y=xg$ and for the second take $x=yh$.

Choose nonnegative $r,s$ with $r+s\ge m-1$. We claim that **at least one** of these two prescribed pairs admits a ladder on $n$ points throughout:
$$
                 (g b^r,h)\ \text{at lag }m+r,\qquad
                 (g,h a^s)\ \text{at lag }m+s .
$$
They are lag pairs by intertwining. For the first, the required intermediate sets at stages $r+i$ are $A_i c^r\cup B_i$. At earlier stages $l<r$ the whole set lies on the graph of $a^{r-l}g$ by $ha^{r-l}g=b^{m+r-l}$. For the second, the required sets at stages $j=0,\ldots,m$ are $A_j\cup B_j c^s$. At later stages $l>m$ the first coordinate is obtained from the second by $b^{l-m}h$, since $gb^{l-m}h=a^l$. The outside stages therefore cost at most $n$.

Put $\alpha_i=n-|A_i|$, $\beta_i=n-|B_i|$. By [exact interpolation](LAG.md), if both choices fail then there are stages $i,j$ with
$$
        E=A_i c^r\setminus B_i,\quad |E|>\beta_i,\qquad
        H=B_j c^s\setminus A_j,\quad |H|>\alpha_j .
$$
The inclusions above require $i<m-r$ and $j>s$. Hence $i<j$.

Advance only the first coordinate by $a^{j-i}$. This sends $A_i$ onto $A_j$, and $B_i$ into $B_j$. It sends $I_i\cup E$ into $I_j$, since it commutes with $c$ and $A_j c^r\subseteq B_j$ by $j\ge m-r$. On any subset of $A_i$ the loss in size under this map is at most its total loss $|A_i|-|A_j|=\alpha_j-\alpha_i$. Consequently
$$
                   |I_i|+|E|\le |I_j|+\alpha_j-\alpha_i .
$$
Advancing only the second coordinate by $b^{j-i}$ sends $B_j$ onto $B_i$, and $A_j$ into $A_i$. Now $i\le s$ gives $B_i c^s\subseteq A_i$, so $I_j\cup H$ maps into $I_i$. We get
$$
                   |I_j|+|H|\le |I_i|+\beta_i-\beta_j .
$$
Adding gives $|E|+|H|\le\alpha_j+\beta_i$, a contradiction. This proves the claim. Take $r=s=\lfloor m/2\rfloor$ to obtain the upper bound. The reverse bound follows by composing a ladder.

## Examples attaining the bound

For $m=1$ take two identical maps. For $m\ge2$ put
$$
       u=\lfloor m/2\rfloor,\qquad v=m-u,\qquad C=m+u .
$$
The construction modifies the [row and column trees](FINITE.md) by placing a common trunk before the branching, forcing **one depth loss for all labels** in each direction.

Take a $q$ by $q$ array. Colour any $B$ cells black and the other $W$ cells white using the table
$$
\begin{array}{c|ccc}
 &q&B&W\\ \hline
 m=2u & 2u+2 & q^2/2 & q^2/2\\
 m=2u+1 & 2u+1 & qu+1 & qv-1 .
\end{array}
$$
In both cases $B+W=q^2$, $W\ge B$, $W>qu$ and $qu+Bv=qv+Wu$.

Give each label $p$ (one per cell) a different integer $D_p\ge4m$, with gaps at least $4m$. In both trees take a root of depth zero and a single trunk to depth $C$. In $X$ attach a stem of length $u$ per row, in $Y$ a stem of length $v$ per column, starting at the end of the trunk. At the far end of its respective stem, attach a private path for each label with the following lengths:
$$
\begin{array}{c|cc}
     &X&Y\\ \hline
 p\text{ black}&D_p+v&D_p\\
 p\text{ white}&D_p&D_p+u .
\end{array}
$$
Thus the common size is
$$
            n=1+C+qu+\sum_p D_p+Bv=1+C+qv+\sum_p D_p+Wu .
$$
Each map fixes the root and otherwise takes the parent. Identify the two sets with one $n$-element set, matching the roots. Send each path to its namesake in the other tree, reducing depth by $u$ from $X$ and by $v$ from $Y$, truncating at zero. The leaf depths allow these shifts. Both maps send all shared stems into the opposite trunk, so they are well-defined. They intertwine the parent maps and both round trips reduce depth by $m$. This realizes lag $m$.

### Why a shorter ladder is impossible

Consider any lag-$l$ pair with $1\le l<C$. Its arrows send roots to roots and do not increase depth. The image of a leaf must have depth at least its source depth minus $l$ by the round trip. This is beyond the opposite stems. Images of two distinct leaves cannot lie on one private path, since applying the reverse arrow would then give comparable ancestors, whereas the two ancestors $l$ levels up remain on distinct private paths.

Thus the labels are permuted in each direction. The leaf of label $p$ cannot go to a label with a smaller $D$, because the target depth there is at most $C+D_p-4m+m$, while the image depth is at least $C+D_p-l$ and $l<2m$. The two permutations are therefore identities. Along a labelled path each arrow is a depth shift with truncation at zero, since the leaf determines every ancestor. Its loss is between zero and $l$. The common vertex at depth $C$ still has positive image depth, so the losses are identical across all paths in that direction.

Each row stem end in $X$ belongs to paths going to different columns. Hence it must go to depth at most $C$ in $Y$, so the forward loss is $u+r$ for some $r\ge0$. The reverse loss is likewise $v+s$ with $s\ge0$. On a leaf the round trip gives $l=m+r+s$. In particular the least lag is $m$.

If such a pair comes from an $l$-step ladder, consider stage $i=u+r$. The two coordinates of the pairs defining $Z_i$ in [the interpolation theorem](LAG.md) have equal depths. There are all $1+C$ trunk pairs including the roots. For a black cell, using the forward image gives $D_p+v-r$ further depths above $C$. For a white cell the reverse image gives $D_p+u-s$ such depths. At these depths the two coordinates identify the row and column, so different labels contribute disjoint pairs. Consequently
$$
\begin{aligned}
 |Z_i|-n&\ge Wu-qu-Br-Ws\\
         &\ge Wu-qu-W(u-1)=W-qu>0 ,
\end{aligned}
$$
since $r+s=l-m\le u-1$. This excludes every shorter ladder on the prescribed set. The upper bound supplies one of length $C$. All lower bounds also apply to pointed arrows, and the displayed lag pair preserves the roots. Removing the marked roots gives the partial examples on $n-1$ points.
