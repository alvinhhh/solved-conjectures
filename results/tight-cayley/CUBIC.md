# Cubic inputs and a prime obstruction

For a connected cubic graph the [tight embedding problem](PROOF.md) has the
following two tests. They can both succeed.

* At degree **four**, take four copies of a finite abelian group $H$.
  Join consecutive layers along the path $1,2,3,4$ by the identity
  matchings. Add the matchings $1\to3$ and $2\to4$ given by the same
  translation $u$, and $4\to1$ by a translation $v$. These are all the
  edges, taken undirected. Existence of this description is necessary
  and sufficient. The order of the host is $5|H|$.
* At degree **six**, the graph must be an abelian Haar graph, and every
  such graph works. The host has order $3n/2$.

There is no other tight degree. In the first test one need only try
partitions with perfect matchings between each pair of parts. Identify
the layers along the path, then check equality of the two indicated
permutations and commutation with the third. Connectedness makes the
generated action transitive, so the evaluation argument of the main
proof supplies $H$. For instance $K_4$ works at degree four by taking
$H$ trivial. The cube works at both degrees. At degree four take
$H=\mathbb Z/2$ and $u=1$, $v=0$. The resulting connected cubic bipartite
graph on eight vertices is $K_{4,4}$ minus a perfect matching, which is
also an abelian Haar graph. To see bipartiteness, use the parity of
the group coordinate plus the layer number.

## 1. A weighted version of prime tiling periodicity

In a tight embedding of any of our regular inputs, put $r=d-k$
and suppose $p=d+r$ is prime. Then **$r=1$**. Moreover all translations
by $p\Gamma$ preserve the omitted set $W$.

For the proof, write $f=1_W$, let $T_s$ translate the argument by $s$
and put $A=rI+\sum_{s\in S}T_s$. The quotient matrix gives $Af=r\mathbf1$,
hence $A^pf=rp^{p-1}\mathbf1$. All operators commute. Reducing modulo
$p$ and applying the binomial theorem gives, for every $x$,

$$
 r f(x)+\sum_{s\in S} f(x+ps)\equiv 0\pmod p .
$$

The expression is between zero and $p$. It is positive when $f(x)=1$
and less than $p$ when $f(x)=0$. Consequently $f(x+ps)=f(x)$ for all
$s$. The generators span the host, proving the period assertion.

The nonconstant function $f$ now descends to $\Gamma/p\Gamma$. In
its finite Fourier expansion some nontrivial character $\chi$ has
nonzero coefficient. Comparing the corresponding coefficients in
$Af=r\mathbf1$ gives

$$
 r+\sum_{s\in S}\chi(s)=0.
$$

Every summand, including the $r$ copies of 1, is a $p$th root of unity.
Such a vanishing sum of length $p$ uses each root once. Indeed its
polynomial of multiplicities has degree at most $p-1$ and must be a
multiple of $1+X+\cdots+X^{p-1}$ by irreducibility. Evaluating at one
fixes the multiple. Thus $r=1$.

For $r=1$ the period calculation is the classical prime-tile argument,
due to Szegedy, as recalled in [Horak and Kim, Theorem 16 and Remark 17](https://arxiv.org/pdf/1603.00051#page=9).
Here the repeated zero shift permits the reduction from the weighted
equation. A direction of order two cannot occur when $p$ is odd,
since then $ps=s$ would preserve the nonempty independent set $W$.
The test with $p=7$ and $r=2$ excludes $d=5$ for cubic graphs.
The only remaining non-endpoint possibility is $d=4$.

## 2. The four-layer description

In the cubic case $d=4$ we have $p=5$ and $S=\{\pm a,\pm b\}$.
Every point of the group is uniquely expressible as $w+s$ with
$w\in W$ and $s\in S\cup\{0\}$. Pull $W$ back along
$(i,j)\mapsto ia+jb$ on $\mathbb Z^2$. By §1 this inverse image is
periodic modulo five in each coordinate, so it gives a subset $B$
of $\mathbb F_5^2$. The five translates of $B$ by the central point
and the four signed coordinate vectors partition the plane. In
particular $|B|=5$.

Two distinct centers cannot differ by the difference of two points
of the cross, since their crosses would intersect. The forbidden
differences $\pm e_i$ and $\pm 2e_i$ exclude both coordinate axes.
Thus each coordinate projection of $B$ is a bijection. Write
$B=\{(x,g(x)):x\in\mathbb F_5\}$ with $g$ a permutation. The
differences $(1,\pm1)$ are also forbidden, so $g(x+1)-g(x)$ is always
$2$ or $-2$. If $q$ of the five increments are $2$, summing them
gives $4q-10=0$ modulo five. Hence $q=0$ or $5$, and $B$ is the affine
line $g(x)=g(0)\pm 2x$ with a single choice of sign.

Translate the origin into $W$. The kernel of the surjection from
$\mathbb Z^2$ lies in the inverse image of $W$, which is now a subgroup
of index five. Hence $W=H$ is a subgroup of index five in $\Gamma$.
Choose the generator of the quotient so that $a$ has image 1, and
reverse $b$ if necessary so that its image is 2. The visible layers
are $H+ia$ for $1\le i\le4$. Put

$$
 u=b-2a,\qquad v=b+3a.
$$

The $a$-edges give the identity matchings along the path. The
$b$-edges between visible layers give exactly the other three
matchings in the statement.

Conversely for any $H,u,v$ as in the statement put
$\Gamma=(H\oplus\mathbb Z)/\langle(u-v,5)\rangle$,
$a=[(0,1)]$ and $b=2a+u$. The subgroup $H$ embeds and every element
is uniquely $h+ia$ for $0\le i<5$. This follows by reducing the
integer component modulo five. Then $5a=v-u$. The four signed
directions are distinct modulo $H$, so they form a connection set.
The layers $1,2,3,4$ induce exactly the displayed graph and $H$
is independent. This proves sufficiency.

## 3. Other small prime cases

The four-layer argument has a useful extension. Suppose $p=d+r$ is
one of $3,5,7,11$. Necessarily $d=p-1$ by §1. Write $m=(p-1)/2$.
The following representation is necessary and sufficient.

Use $p-1$ visible layers indexed by $1,\ldots,p-1$, each a copy of
a finite abelian group $H$. Choose $t,u_1,\ldots,u_m\in H$ with
$u_1=0$. From $(h,i)$ to layer $i+j$ modulo $p$, for $1\le j\le m$,
include the undirected edge to the point with coordinate

$$
 h+u_j+\lfloor(i+j)/p\rfloor t,
$$

omitting the edge if the destination layer is zero. These are all
the edges. For sufficiency take
$(H\oplus\mathbb Z)/\langle(-t,p)\rangle$, let $a=[(0,1)]$,
and use the steps $\pm(ja+u_j)$. The distinct quotient residues
ensure that the prescribed layers are induced and the omitted layer
is independent. This direction works for every odd $p$.

For necessity select one direction from each opposite pair. The
surjection $\mathbb Z^m\to\Gamma$ taking the coordinate vectors to
these directions pulls $W$ back to the centers of a tiling by the
discrete cross $\{0,\pm e_1,\ldots,\pm e_m\}$. For $m=1$ the centers
are a coset of $3\mathbb Z$, and $m=2$ was proved directly above.
For $m=3$ use [Horak and Kim, Theorem 24](https://arxiv.org/pdf/1603.00051#page=12),
and for $m=5$ use [Horak and Hromada, Theorem 13](https://arxiv.org/pdf/1206.4436v3#page=8).
For the last application replace each lattice point by its unit cube.
The discrete partition gives a tiling by integer-centered crosses in
five dimensions, so the lattice conclusion applies directly.
Thus in all four cases the centers are a coset of an index-$p$
sublattice.

As in §2 this makes $W$ a coset of a subgroup $H$ of index $p$.
Take the origin in that coset. The directions have every nonzero
residue once because the $p$ translates of $W$ partition the group.
Choose a direction $a$ of residue 1 and write the direction of residue
$j$ as $ja+u_j$ for $1\le j\le m$. Setting $t=pa$ gives precisely
the formula. We use the lattice conclusions only in the dimensions
specified.

## Related results

For a perfect code in an abelian Cayley graph, the partition by its
translates is classical. See [Lee](https://doi.org/10.1002/jgt.1016)
and the account in [Rooney, Theorem 4.1](https://arxiv.org/pdf/2107.09758#page=6).
The relationship between a subgroup that is a regular set and a cover
of a complete graph appears in
[Wang, Xu and Zhou, Theorem 2.6](https://arxiv.org/pdf/2310.01793#page=6).
For the class of good abelian groups,
[Cameron, Yap and Zhou, Theorem 3.1(b)](https://arxiv.org/pdf/2507.11871#page=4)
give coset rigidity for perfect codes at degree $p-1$ when $p$ is a proper
odd prime divisor of the group order. Here the small-prime descriptions
use the cross tiling results without a good-group assumption. Earlier
results on crosses in dimensions two and three include
[Horak and AlBdaiwi](https://doi.org/10.1007/s00454-011-9373-5).
