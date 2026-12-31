# Every intermediate distance occurs

Fix integers $m\ge1$ and $0\le t\le\lfloor m/2\rfloor$. There are two finite rooted trees with least positive shift lag $m$ and shortest positive primary length $m+t$. In fact, in each of the full and partial transformation monoids this pair of minima occurs on **every sufficiently large finite set**.

For $m=1$ identical maps suffice. Assume $m\ge2$, and use exactly the two trees in [the sharp bound](SHARP.md), with parameters $u,v,C,q,B,W,D_p,n$ as there. Put
$$
                         f=\max(0,W(u-t)-qu).
$$
Add $f$ new leaves directly at the root in each tree, increasing the common size to $n+f$. Send them to the other root under both lag witnesses. This preserves the equations, since $m\ge1$.

For any lag $l<C$ the deep leaves still map into the private paths, since their images have depth greater than one and beyond all stems. The rigidity proof therefore still forces shifts $u+r,v+s$ on the original paths, with $r,s\ge0$ and $l=m+r+s$. In particular the least lag is unchanged. If $l<m+t$, the stage $u+r$ requires at least
$$
             n+Wu-qu-Br-Ws\ \ge\ n+W(u-t+1)-qu\ >\ n+f
$$
points, because $W\ge B$ and $W>qu$. This excludes every shorter ladder.

## Fitting all stages

For $l=m+t$ choose the shifts $u,v+t$ and send the new leaves to the opposite root. This is the original pair with the reverse arrow followed by $t$ parent steps. At every interior stage the new leaves give only the pair of roots. It suffices to bound the [canonical sizes](LAG.md) on the original trees by $n+f$.

Consider stage $i=u+x$ with $0\le x\le v+t$. In a pair with first depth $d>0$ the second depth is $d+x$. At first depth zero the second ranges from zero through $x$. Thus the pairs with first depth at most $C$ are indexed by the vertices of $Y$ of depth at most $C+x$. Their first coordinate is the unique trunk point at depth $\max(0,d_Y-x)$, with $d_Y$ the second depth. All these pairs occur by using the reverse image along sufficiently long paths. Their number is
$$
               1+C+qx+(q^2-q)(x-v)_+,\qquad z_+=\max(z,0).
$$
For first depth greater than $C$, both coordinates determine their respective row and column. On each label the two images run without gaps along the same diagonal. The counts from their union equal the larger of their two lengths beyond first depth $C$. For black labels this is
$\max(D_p+v-x,D_p-t)$ and for white labels it is $\max(D_p-x,D_p+u-t)=D_p+u-t$.
Consequently the size as a function of $x$ is convex, being a sum of affine functions and maxima of affine functions. At $x=0$ it is $n+W(u-t)-qu$. At $x=v+t$ it is $n$.

In the other direction, at $i=u-z$ with $0\le z\le u$, the pairs at second depth at most $C$ are indexed by all vertices in $X$ through depth $C+z$. This gives $1+C+qz$ pairs. Beyond second depth $C$ the two lengths at a label are now
$$
             A_p-C-u,\qquad B_p-C-v-t-z ,
$$
where $A_p,B_p$ are the **full leaf depths** in $X,Y$. Again take their maximum at each label. The sum is convex on this side too, and at $z=u$ the size is $n$. Hence every stage requires at most $n+f$ points. The interpolation theorem gives the promised ladder.

## All larger sizes

One may also adjoin any number $h$ of isolated fixed points on each side. Extend the upper-bound witnesses by matching these points bijectively and using the inverse bijection in the other direction. This adds exactly $h$ canonical pairs at each stage. Conversely the lag equations force bijections on the fixed-point sets. For $l<C$ the roots of the large trees must still correspond, since the image of a deep leaf is a nonfixed vertex and following its parents reaches the opposite tree root. The other $h$ fixed points therefore contribute $h$ distinct additional pairs in the lower bound. For $t=u$ the lower-bound argument uses only $l<C$, which is all that is required.

Thus a common sufficient threshold for the full monoid at a given $m\ge2$ is $n+u(W-q)$, with $D_p$ taken as $4m,8m,\ldots,4mq^2$. For partial maps mark the tree root throughout and subtract one from the threshold.
