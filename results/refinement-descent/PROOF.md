# When spreading creates a ray

[Question and answer](README.md) · [Finite verification](verify.py)

## Definitions

Let $K\ge2$. A normalized potential $u$ on $\{0,\ldots,K\}$ is nonconstant, nondecreasing, and has a zero increment. Put

$$
 v(s)=\min_{a+b=s}\bigl(u(a)+u(b)\bigr).
$$

A pair attaining this minimum is **tight**. The tight graph has a row copy and a column copy of the index set. It has **total support** if each edge occurs in a perfect matching. Write $Z(u)$ for the real vector space of $w$ such that $w(a)+w(b)$ is constant over the tight pairs of each fixed sum $s$. A normalized $u$ is a **ray** exactly when $\dim Z(u)=3$, since $1$, the index and $u$ are linearly independent and belong to $Z(u)$.

For an integer $m\ge2$ put $u'(i)=u(\lceil i/m\rceil)$ on $\{0,\ldots,mK\}$. This is the spread operation of [Chaudhary and Khandelwal, §4.2](https://arxiv.org/pdf/2610.30058v1#page=15). We first give a criterion for an arbitrary normalized potential.

## The dimension formula

Use the authors' graph $\Theta(u)$ on $1,\ldots,K$. For each $s$, make the set of positive indices occurring in a tight pair of sum $s$ a clique. Call a tight pair **internal** if both indices are positive, and **flat** if in addition $v(s)=v(s-1)$.

A component of $\Theta(u)$ is active if it contains an index of an internal pair. An inactive component is a singleton, since two different positive indices on a common tight level require at least one internal pair. Let $A$ be the number of active components and $B$ the number of inactive ones. Define

$$
 W=\{w\in Z(u):w(a)=w(a-1)\text{ whenever some }(a,b)\text{ is flat}\}.
$$

**Theorem 1.** For every $m\ge2$,

$$
 \dim Z(u')=\dim W+A+(m-1)B.
$$

In particular $u'$ is a ray exactly when $\Theta(u)$ is connected and $\dim W=2$. This decision is independent of $m$. If a tight permutation fixes zero, then $W$ is simply the space of $w\in Z(u)$ flat at every zero increment of $u$.

### Tight pairs after spreading

Write $i=ma-r$, $j=mb-t$, with $0\le r,t<m$. Block zero consists only of index zero. The minimum at sum $i+j$ is $v(\lceil(i+j)/m\rceil)$. Indeed $v$ is nondecreasing by lowering a positive index of a minimizing pair. Every pair on the indicated coarse sum can be placed on the fine sum by taking the required offset in a positive block, except at sum zero where both indices are zero. The only other possible coarse sum is one larger. Thus a fine pair is tight precisely when $(a,b)$ is tight and either $r+t<m$ or $(a,b)$ is flat. In the latter case with $r+t\ge m$ both offsets are positive. This is [Lemma 4.5](https://arxiv.org/pdf/2610.30058v1#page=15).

If $(a,b)$ is flat then $u(a-1)=u(a)$, since a strict decrease would give a smaller value at $s-1$. Moreover $(a-1,b)$ is tight there. The same holds with the roles interchanged. In particular the two cliques for $s$ and $s-1$ share a positive index. Both lie in the same active component.

### Recovering all the parameters

Take $z\in Z(u')$. For any internal tight pair $(a,b)$ compare offsets $(r+1,0)$ and $(r,1)$ for $0\le r\le m-2$. This gives

$$
 z(ma-r)-z(ma-r-1)=z(mb)-z(mb-1).
$$

Consequently each block meeting an internal tight pair is affine. More generally, on any one tight level $s$ the difference between the values of the sums of $z$ at fine levels $ms$ and $ms-1$ equals the last increment of every positive block in the clique. A block in an active component that meets no internal pair can enter the component only through a tie of $(a,0)$ with an internal pair on the same level. Comparing offsets $r$ and zero on these two pairs for every $r$ makes this block affine too. Hence the slope is one number $c_C$ for each active component $C$.

Set $w(0)=z(0)$. On positive blocks set $w(a)=z(ma)-ma\,c_C$, using slope zero on inactive blocks. Then $w\in Z(u)$ by comparing fine pairs at sum $ms$. Indeed the subtracted terms on every tight pair add up to the same $ms\,c_C$ whenever there is a choice of pairs. For a flat pair $(a,b)$ compare offsets $(1,m-1)$ with offsets $(0,0)$ on $(a-1,b)$. Both realize the tight fine level $m(s-1)$ and have the same total slope contribution. This gives $w(a)=w(a-1)$.

Conversely take any $w\in W$ and any real slopes $c_C$ on the active components. Define $z(0)=w(0)$ and

$$
 z(i)=w(a)+i\,c_C\qquad(i=ma-r,\ a\in C)
$$

on active blocks. On every inactive block set $z(ma)=w(a)$ and assign the other $m-1$ values freely. Such a block either has no tight neighbor or occurs only opposite zero with no other unordered minimizer. It cannot enter a comparison with a flat pair on the next coarse level, since such a pair would put it in the same active clique component.

For active blocks, tight pairs at the same fine sum and coarse sum give the same total by the definition of $Z(u)$ and equality of the slopes in the clique. When the coarse sums differ, the larger comes from a flat pair $(a,b)$. Replacing it by $(a-1,b)$ preserves the sum of the $w$ values, and the slope terms agree because the fine sum is fixed and the cliques share a positive index. This proves compatibility. All parameters are recovered uniquely by the preceding construction, proving the dimension formula.

There is at least one active component by $(K,K)$, and $W$ contains the independent vectors $1,u$. This proves the ray criterion. Finally, if $\sigma$ is a tight permutation fixing zero and $u(q)=u(q+1)$, take $j=\sigma(q)$ for $q>0$ and $j=1$ for $q=0$. Then $(q,j)$ is tight and $j>0$. By monotonicity of $v$, the equal cost at $(q+1,j)$ makes this a flat pair. Thus $W$ imposes exactly the stated zero increments.

## Total support

**Theorem 2.** The spread has total support if and only if the original tight graph has total support and every connected component of that bipartite graph outside the component of zero contains a flat pair. This criterion, too, is independent of $m\ge2$.

If the spread has total support, lift any given original tight edge at offsets zero. A tight permutation using this lift projects to a matrix of block counts with row and column sums $m$ except at zero, where both sums are one. Add $m-1$ to entry $(0,0)$ and divide by $m$. A permutation in a Birkhoff decomposition through the given edge is a tight original permutation. This is the descent argument of [Proposition 4.10(a)](https://arxiv.org/pdf/2610.30058v1#page=16).

Now suppose the original graph has total support. Take a tight permutation $\sigma$ fixing zero, possible since $(0,0)$ is tight. Contract its matching edges and direct each tight pair $(a,b)$ from $a$ to $\sigma^{-1}(b)$. Every arc lies on a directed cycle, since a tight permutation using it gives a cycle after contraction. Conversely a directed cycle gives a matching through each of its arcs by switching along the cycle. Thus total support is equivalent, given the matching, to strong connectivity on each weak component of this digraph. The weak components correspond to the original bipartite components.

Lift the matching by reversing the offsets within each positive block, and fix zero. This is a tight permutation. Over an arc $a\to a'$ between positive blocks the lifted digraph contains exactly the arcs

$$
 (a,r)\longrightarrow(a',r')\quad\text{with }r\le r',
$$

together with all the remaining offset choices when $(a,\sigma(a'))$ is flat. Indeed the fine column offset is $m-1-r'$. Arcs to or from zero lift for every positive-block offset. No arc joins distinct original components.

Within the component of zero, follow paths to and from zero at constant offsets, choosing the desired new offset upon leaving zero. Within any other component, paths at constant offset still exist. A single flat pair permits changing from any offset to any other by routing through its arc. In either case the lift is strongly connected. Without such a pair offsets never decrease, and the arc from offset 0 to offset 1 over a matching edge cannot lie on a cycle. This proves Theorem 2.

## An explicit failure of descent

Take $K=10$ and

$$
 u=(0,2,2,4,5,6,7,7,8,9,10).
$$

The increments are $(2,0,2,1,1,1,0,1,1,1)$. Prepending a zero gives exactly the core in [Chaudhary and Khandelwal, §4.1](https://arxiv.org/pdf/2610.30058v1#page=14), where they already note that deleting this zero gives a non-ray. Prepending one zero and spreading all the increments are different operations. We verify the coarse claim below to exhibit the specific direction lost under spreading.

Here $u(i)=i+\mathbf1_{\{1,3,4,5,6\}}(i)$. The following is the complete table of unordered minimizing pairs. It can be checked by addition. The minimum at sum $s$ is $s+1$ for $s=1,3,5,6,13$ and $s$ otherwise.

| Sum | Pairs | Sum | Pairs |
|---:|:---|---:|:---|
|0|(0,0)|11|(2,9)|
|1|(0,1)|12|(2,10)|
|2|(0,2)|13|(3,10), (4,9), (5,8), (6,7)|
|3|(0,3), (1,2)|14|(7,7)|
|4|(2,2)|15|(7,8)|
|5|(0,5), (2,3)|16|(7,9), (8,8)|
|6|(0,6), (2,4)|17|(7,10), (8,9)|
|7|(0,7)|18|(8,10), (9,9)|
|8|(0,8)|19|(9,10)|
|9|(0,9), (2,7)|20|(10,10)|
|10|(0,10), (2,8)|||

The vector $\chi=\mathbf1_{\{0,2\}}$ belongs to $Z(u)$ by the table. In fact $1$, the index, $u$ and $\chi$ form a basis. They are independent by restriction to $0,1,2,7$. For the upper bound, the ties at sums $3,5,6,9,10$ determine coordinates $3,5,6,9,10$ from $0,1,2,4,7,8$. The tie at 16 gives $2w(8)=w(7)+w(9)$, and the first two pairs at 13 give $w(4)=w(3)+w(10)-w(9)$. Four parameters therefore suffice. In particular $u$ is not a ray.

The tight permutation $\sigma=(0,2,1,10,9,8,7,6,5,4,3)$ is written as a list of images. In the directed graph above every site except 4 reaches zero in one step, and $4\to1\to0$. Zero reaches every site except 9 in one step, and $0\to2\to9$. The tight graph is connected and has total support. Theorem 2 gives the same conclusion for every spread.

Finally $\Theta(u)$ is connected. The clique for 13 joins 3 through 10, the clique for 3 joins 1 and 2 to 3. The two zero increments of $u$ are at $1\to2$ and $6\to7$. For a vector $w=\alpha+\beta i+\gamma u+\delta\chi$ the corresponding increments are $\beta+\delta$ and $\beta$. Thus $W$ has dimension two, and Theorem 1 makes every spread a ray.

This gives the negative answer with total support for every $m\ge2$. The flat levels 4 and 14 exhibit the lost degree of freedom directly. For $\chi$, the change of the tight pair sum at 4 is one and at 14 is zero, so the sufficient hypothesis of [Proposition 4.10(b)](https://arxiv.org/pdf/2610.30058v1#page=16) fails.
