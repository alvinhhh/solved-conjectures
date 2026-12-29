# A graph criterion for arbitrary shift conjugacy

The condition here uses one labelled graph per element. It applies
without an idempotent, an exponent bound or cancellation. Together with
[the ideal criterion](PROOF.md) and the [positive covers](COVER.md) this
gives three ways to recognize the universal case of
[Proposition 3.7](https://arxiv.org/pdf/2301.04252v3#page=16).

We use the classical idea of realizing shift equivalence by an
automorphism on a direct limit. Compare
[Şimşir and Tezer, Theorem 2.1](https://doi.org/10.4064/ap102-1-7)
for endomorphisms of finitely generated groups, and the
[Szymczak construction](https://doi.org/10.1007/s10884-023-10332-9)
for shift equivalence in a category. Here the underlying object is
the free cyclic right act of $T=S^1$. This is why no finite generation
hypothesis on the semigroup is needed.

For each $x\in S$ stack copies of $T$ at levels $i\ge0$. Identify
$(u,i)$ with $(xu,i+1)$ and write $[u,i]_x$ for the resulting
vertices. Equivalently,
$$
 [u,i]_x=[v,j]_x\quad\Longleftrightarrow\quad
 \exists k\ge0:\quad x^{k+j}u=x^{k+i}v.                         \tag{1}
$$
Indeed the right side tests equality at a common level $i+j+k$,
and any witness at a lower level can be pushed up. Give each vertex
a labelled edge for every $t\in T$ to $[ut,i]_x$ and an additional
distinguished edge to $[u,i+1]_x$. The additional edge defines a
bijection with inverse $[u,i]_x\mapsto[xu,i]_x$. The labels can be
restricted to any fixed monoid generating set together with the
additional edge. There is **no marked vertex**.

**Graph test.** Two elements are shift conjugate if and only if their
graphs are isomorphic with the labels fixed. In particular, universal
shift conjugacy is equivalent to a single isomorphism type of these
graphs.

**Proof.** A shift of positive lag $m$ with
$xg=gy,\ yh=hx,\ gh=x^m,\ hg=y^m$ gives inverse maps
$$
 [u,i]_y\mapsto[gu,i]_x,\qquad
 [v,j]_x\mapsto[hv,j+m]_y .
$$
The intertwining identities make these well defined. The product
identities make each composite a move up $m$ levels along the
identifications. All labels are preserved.

Conversely let an isomorphism from the graph for $y$ to the one for
$x$ take $[1,0]_y$ to $[g,i]_x$, and its inverse take $[1,0]_x$ to
$[h,j]_y$. By label preservation the two maps have values
$[gu,i+a]_x$ at $[u,a]_y$ and $[hv,j+b]_y$ at $[v,b]_x$. Apply these
formulas to $[1,0]_y=[y,1]_y$, its counterpart for $x$, and both
inverse identities at level zero. By (1), for every sufficiently
large $d\ge1$ we obtain
$$
 x^d xg=x^d gy,\quad y^d yh=y^d hx,\quad
 x^d gh=x^{d+i+j},\quad y^d hg=y^{d+i+j}.
$$
Put $G=x^d g,\ H=y^d h$. Now $xG=Gy$ and $yH=Hx$, so
$GH=x^d Gh=x^{2d+i+j}$ and $HG=y^d Hg=y^{2d+i+j}$.
Thus we have a shift, even with both multipliers in $S$. $\square$

For example, when $x$ is idempotent the graph is the right ideal
$xT$ with the extra edge a loop at every vertex. The map sends
$[u,i]_x$ to $xu$. The levels needed in (1) can be unbounded as the
representatives vary. In the monoid of self-maps of the nonnegative
integers with ordinary composition, put $x(n)=\max(n-1,0)$ and let
$c_i$ be constant at $i$. Then $x^k c_i=x^k c_0$ first holds for
$k=i$. The proof uses only four eventual equalities per isomorphism.
