# How much padding can be prescribed in advance?

Fix a lag $m\ge1$. In the setting of [exact interpolation](LAG.md) take equal finite endpoint sizes $n$, optionally with a marked point. For nonnegative integers $r,s$ consider the padded composites
$$
                    (gb^r,ha^s)\qquad\text{of lag }m+r+s .
$$
Say a pair **fits** if it can be realized on $n$ points at every stage. We ask for a guarantee valid for every finite size and every initial lag-$m$ pair.

1. **One prescribed pair.** The displayed pair always fits if and only if
$$
             ri+s(m-i)\ \ge\ i(m-i)\qquad(1\le i<m).
$$
   For $m\ge2$ the least possible sum $r+s$ giving this guarantee is $\lceil m/2\rceil$.
2. **A choice of two directions.** At least one of $(gb^r,h)$ and $(g,ha^s)$ always fits if and only if $r+s\ge m-1$. The lengths here are $m+r$ and $m+s$ respectively. In particular, for odd $m>1$ one can save a step by looking at the pair before deciding which direction to pad.

These assertions concern prescribed composites. The [sharp distance theorem](SHARP.md) allows arbitrary composites.

## The upper bounds

Use $A_i,B_i,I_i,c$ from [the directional argument](SHARP.md), which already proves sufficiency in part 2. With both paddings applied, stage $r+i$ has canonical set
$$
                       A_i c^r\cup B_i c^s .
$$
At stages $l<r$ the second coordinate is determined by the first via $a^{r-l}g$. At stages $l>r+m$ the first is determined by the second via $b^{l-r-m}h$. The stages $i=0,m$ also fit, by the inclusions in that argument.

Fix $0<i<m$ and put $D_j=|A_i c^j\setminus B_i|$ for $j\ge0$. This is a nonincreasing sequence since $A_i$ is closed under $c$. Its drops $D_j-D_{j+1}$ are nonincreasing too. In fact applying $c$ maps
$$
       (A_i c^j\setminus A_i c^{j+1})\setminus B_i
$$
onto a set containing $(A_i c^{j+1}\setminus A_i c^{j+2})\setminus B_i$. Any preimage in $A_i c^j$ of a point in this latter set lies outside $A_i c^{j+1}$ and outside $B_i$ by closure. Now $D_{m-i}=0$ and $D_0\le n-|I_i|$, so convexity gives
$$
               D_r\le (1-r/(m-i))_+(n-|I_i|),
               \qquad x_+=\max(x,0).
$$
Interchanging the two images gives $|B_i c^s\setminus A_i|\le (1-s/i)_+(n-|I_i|)$. Every remaining point of the union belongs to $I_i$. Under the condition in part 1 the two positive-part coefficients sum to at most one. This proves sufficiency.

For $m\ge2$ the inequalities at the middle integer(s) give $r+s\ge\lceil m/2\rceil$. For odd $m=2k+1$ their sum gives $(2k+1)(r+s)\ge2k(k+1)$. Conversely choose $r+s=\lceil m/2\rceil$ and $|r-s|\le1$. Writing $x=i-m/2$, the left side minus the right side in part 1 is
$$
                 x^2+(r-s)x+\tfrac m2(r+s-m/2).
$$
For even $m$ the first two terms have nonnegative sum since $x$ is an integer. For odd $m$ their sum is at least $-1/4$ and the last term is $m/4$.

## Necessity

For any positive integers $u+v=m$ use the trunk and array construction in [the sharpness proof](SHARP.md), now without requiring $u\le v$. Keep the stem lengths $u,v$ and the same two rules for private lengths. Take the trunk length $C=2m$, and take $q$ an arbitrarily large multiple of $m$, with
$$
            B=q((q-1)u+v)/m,\qquad W=q((q-1)v+u)/m .
$$
These are integers summing to $q^2$, and $qu+Bv=qv+Wu$. The endpoint sizes agree and the depth shifts $u,v$ give a lag-$m$ pair. If $r<v$ and $s<u$, the padded arrows have losses $u+r,v+s$. At stage $u+r$, counting black cells in the first image and white cells in the second as before, the excess of the required size over $n$ is at least
$$
                 Wu-qu-Br-Ws=Bv-qv-Br-Ws .
$$
If part 1 fails at $i=u$, then $ru+sv<uv$, in particular $r<v$ and $s<u$. Dividing the excess bound by $q^2$ gives a limit of $(uv-ru-sv)/m>0$ as $q$ increases. This excludes a universal guarantee.

If $r+s\le m-2$, choose $u=s+1$, $v=m-u\ge r+1$. Applying the same bound to the two separate choices gives $B(v-r)-qv$ and $W(u-s)-qu$. Both are positive for all sufficiently large $q$, on the **same** input. This proves necessity in part 2. The examples preserve the roots, so both results also apply to partial transformations.
