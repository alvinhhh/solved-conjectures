# The minimum right at the transition

Write $\varphi(G)=\max_{x,y}H(x,y)$ for simple random walk on a connected simple graph, and $\varphi_*(n,m)$ for the minimum over such graphs with $n$ vertices and $m$ edges. Put $k=m-n+1$ and $M=2m+1$. We use the [directed edge recursion](ESCAPE.md), the [sharp cutoff](SHARP.md) and the [subdivision calculation](SUBDIVISION.md).

**Theorem.** At $5n=16(k-1)$ the integer parameters are exactly $n=16b$, $m=21b$ for positive integers $b$. As $b$ tends to infinity,
$$
 \frac{\varphi_*(16b,21b)}{42b}=\frac{104}{105}
   +O\big((\log b)^{-\log_6(7/6)}\big).
$$
For any sequence at these sizes with $\varphi(G)/(2m)\to104/105$, eventually $G$ is obtained from a simple $7$-regular graph by replacing every edge by a three-edge path, and the girth of those regular graphs tends to infinity. In particular this holds for every sequence of minimizers.

## Rigidity at equality

Suppose $m\ge12\,000\,000$ and $\varphi(G)<M$. By the [leaf bound](MINIMUM.md) there are no leaves. In the weight argument of SHARP the available total is exactly $42|B|$, where $B$ is the set of branch vertices. Every branch receives exactly 42 and there can be no unused weight. In particular no path joins two nonmiddle ends.

At a middle end the inequalities for a path with a nonmiddle opposite end are both **strict**. This follows by the same concavity check as in SHARP, since every numerical lower bound in its last table strictly exceeds both required values at its column. For equal shares at two middle ends the only way to receive exactly six is $L=3$. Degrees at most five and degrees at least eight have strict surplus. At degree six, if some share exceeds 12 the sum is strictly greater than 42. If every share is at most 12, each satisfies $W\ge6+44z$. Indeed, if $6+44z>12$, a mixed path would give $W>12$ and the only equal share capable of meeting the capped bound is 16. Thus the sum at degree six is at least $42.072$. This leaves degree seven with all shares six, hence all seven paths have length three and lead to middle vertices. Every path has a middle end, so this accounts for all paths and all branches.

Consequently $G$ is a three-edge subdivision of a connected $7$-regular multigraph on $N=2b$ vertices. A loop counts twice in the degree, and parallel edges are allowed at this stage.

## Universal lower bound

On this subdivision the iterates $q^{(t)}$ of ESCAPE depend only on the position of the directed edge measured from the preceding branch. This follows inductively from the constant initialization, even in the presence of loops or parallel paths. The common endpoint parameter solves $1/a=6/(3+a)$, so $a=3/5$. At either position internal to a path,
$$
 C_y=\frac1{1+a}+\frac1{2+a}=\frac{105}{104}.
$$

Use $f(x)=\varphi(G)-H(x,y)$ for such a target $y$. The argument of (1)–(3) in ESCAPE applies with $\varphi(G)$ in place of $M$, since the path structure and the bounds on $q^{(t)}$ have already been established and $0\le f\le\varphi(G)$. Hence, with $t=\lceil8\log M\rceil$,
$$
 \varphi(G)\ \ge\
 \frac{104}{105}\frac{2m-2}{1+7(7/8)^t}-16t
 \ \ge\ \frac{104}{105}\,2m-128\log M-25 .
$$
Here $(7/8)^t\le1/M$ and $(2m-2)/(1+7/M)\ge2m-9$. If $\varphi(G)\ge M$ the last lower bound is automatic. Thus it holds for every graph at the indicated sizes.

## Upper bound for every large even order

Let $F$ be a uniform simple $7$-regular graph on $N=2b$ labeled vertices. By [Friedman's theorem in Bordenave, Theorem 1 and the quantitative estimate (2)](https://arxiv.org/pdf/1502.04482v4#page=2), except with probability at most $N^{-1/2}$ for sufficiently large $N$, all eigenvalues except the first have absolute value at most 6. Indeed $2\sqrt6<6$. This event forces connectivity. Set $g=\lfloor\log_6\log N\rfloor$. By [McKay, Wormald and Wysocka, *Short cycles in random regular graphs*, Corollary 1](https://users.monash.edu/~nwormald/papers/girth.pdf#page=3), since $6^{2g-1}=o(N)$,
$$
 \Pr(\operatorname{girth}(F)>g)
   =\exp\left(-\sum_{j=3}^g\frac{6^j}{2j}+o(1)\right)
   \ge N^{-1/5}\exp(o(1)).
$$
The last step uses $2j\ge6$ and the geometric series. The events therefore intersect for every sufficiently large even $N$. For the qualitative limit alone, take $g$ fixed and use Theorem 1 without (2), then let $g$ increase.

Choose one graph in the intersection at each order. In the notation of SUBDIVISION, truncate $Z$ at steps $0,\ldots,g-1$. The return and specified-neighbor probabilities up to these steps agree with those on the regular tree. Indeed a walk returning to its start, or one to a specified neighbor closed by the reverse edge, has length at most $g$ after closure. It reduces to the empty walk by canceling retraced steps, since otherwise it contains a cycle of length at most $g$. Equivalently its lift to the regular tree closes, and the lifting of the initial walk is unique.

Each finite Green tail is bounded in absolute value by $7(6/7)^g$. The same bound holds for the infinite-tree return and specified-neighbor tails: for each fixed step $j$, take the limit along the selected sequence in $|P^j(x,y)-1/N|\le(6/7)^j$, then sum the geometric bounds. The omitted centering for the initial segment costs at most $g/N$. For all other pairs the initial centered sum is at least $-g/N$. Thus, uniformly,
$$
 J(x,y)\le N(6/5+O(e_N)),\qquad
 J(u,v)=N(1+O(e_N))\quad(u\sim v),\qquad
 e_N=(6/7)^g+g/N .
$$
Substituting in the exact formulas of SUBDIVISION gives $\varphi(G)/(2m)\le104/105+O(e_N)$ for the resulting subdivisions. This proves the stated asymptotic with the universal lower bound.

## Short cycles force a gap

Finally suppose $\varphi(G)/(2m)\to104/105$ at the boundary. Eventually $\varphi(G)<M$, so rigidity applies. Write $\varphi=\varphi(G)$. For a fixed internal target $y$ define the nonnegative errors
$$
 D_t(i,j)=f(i)-r^{(t)}_{ij}f(j)+16t q^{(t)}_{ij}
$$
on oriented edges. The proof of (3) in ESCAPE with the errors retained gives
$$
 D_{t+1}(i,j)\ge r^{(t+1)}_{ij}
 \sum_{w\sim i,\ w\ne j}D_t(w,i)
$$
because the dropped term is $r^{(t+1)}_{ij}(16A^{(t)}_{ij}-d_i)\ge0$. Each coefficient $r^{(t+1)}_{ij}$ is at least $1/d_i\ge1/7$. Also $D_t(y,j)\ge q^{(t)}_{yj}\varphi\ge\varphi/8$.

A cycle of length $h$ in the multigraph, counting a loop as one and two parallel edges as two, gives a simple cycle of length $s=3h$ through an internal target $y$. Proceeding once around it from $y$ to its last edge $w\to y$ gives $D_t(w,y)\ge\varphi/(8\cdot7^{s-1})$ for $t\ge s-1$. On the other hand (1) of ESCAPE gives
$$
 \sum_{w\sim y}D_t(w,y)
  =(\varphi+16t)\sum_{w\sim y}q^{(t)}_{wy}-(2m-2).
$$
At $t=\lceil8\log M\rceil$ the right side divided by $2m$ tends to zero uniformly in the internal target, since the incoming sum tends uniformly to $105/104$. Thus no bounded length cycle is possible along any subsequence. This excludes loops and parallel edges eventually and proves the girth assertion.
