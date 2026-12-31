# A canonical diagram for natural conjugacy

Use three monoids in degree $n$.

- In $K_n$ each element is $c^mD$ for a noncrossing pair matching $D$.
  Every circle contributes one to the nonnegative stored exponent.
- In the Jones monoid $J_n$ use the same matchings and erase circles.
- In the Motzkin monoid $M_n$ also allow singleton blocks. Erase every
  internal component in the product.

All products are stacks in the indicated order. A rectangle $a:i\to j$
has $i$ ordered top points and $j$ ordered bottom points. Its rank is
the number of strings from top to bottom. A full-rank square matching
with no stored scalar is forced to be the identity by planarity.
The empty object is allowed.

The condition for natural conjugacy of $x,y$ is
$$
   xg=gy,\qquad yh=hx,\qquad hxg=y,\qquad gyh=x .                 \tag{1}
$$
See [Araújo et al., (1.8)](https://arxiv.org/pdf/2301.04252v3#page=4).
We give an internal test in the planar monoids. The minimal-object
argument is related to their normal-form descriptions for unrestricted
partition and Brauer monoids in §5. When the ambient monoid changes,
both the allowed retractions and the group on the smaller object
can change.

## Read the normal form from the two rows

In each row of $D$ select some blocks entirely in that row. A selected
pair must have every point strictly between its endpoints in a
selected block. This condition is imposed separately on the two rows.
All other points are called exposed. Require the same number $q$ of
exposed points on the two rows.

Create $a:n\to q$ and $b:q\to n$ from the selected top and bottom
blocks respectively, extending the exposed points in order by through
strings. Neither rectangle has stored circles. Keep the choice just if
$$
                              ba=1_q .                            \tag{2}
$$
Thus in $K_n$ the return stack must create **no** circle. This is
the only distinction between the selection rules for $K_n$ and
$J_n$. Remove the selected blocks from $D$, numbering the remaining
points consecutively on each row. Keep the original scalar, if any.

**Theorem.** Choose the smallest attainable $q$. The resulting
diagram and its scalar are independent of the minimizing choice.
They give a complete invariant of natural conjugacy.

An equivalent algorithm repeatedly makes any proper selection
satisfying (2) until none is possible. In particular no comparison
of two trial conjugators from the ambient monoid is required.

**Proof.** A selection gives $x=azb$ with $ba=1_q$ and $z$ the
diagram that remains. Conversely any such factorization has the
stated form. Indeed $a,b$ have rank $q$ by the return equation,
and in $K_n$ their exponents vanish. Each inner point in $azb$
is attached to a different outer point, so the middle matching
and its scalar can be read off after deleting the exterior blocks.
The interval condition is precisely what permits the other points
of each face to be drawn through to an ordered row. Taking no
blocks is always an option.

Suppose $f$ fixes an element $z$ on both sides. Some positive
power $e$ of $f$ is idempotent. In the finite cases this follows
by eventual periodicity. In $K_q$ the equality $f^i z=z$ forces
every $f^i$ to have zero stored exponent, so the same finiteness
argument applies to its powers.

Any idempotent $e$ of rank $r$ splits as $uv$ with $vu=1_r$.
Cut its through strings in order, taking $u:q\to r$ and $v:r\to q$.
In the scalar case $e^2=e$ first gives zero exponent. Since
$u(vu)v=e$, the return diagram has rank $r$ and no stored scalar.
This proves the assertion, including the rank-zero case whenever
it occurs. If $ez=z=ze$, we obtain $z=u(vzu)v$.

Now let $x=azb$ and $y=dwe'$ be two minimal factorizations,
with $ba=1_q$ and $e'd=1_p$. Given (1), form
$$
                           G=bgd,\qquad H=e'ha .
$$
Then $zG=Gw$, $wH=Hz$, $GwH=z$ and $HzG=w$. For example
$zG=bxgd=bgy d=Gw$, and $GwH=bgyha=bxa=z$.
Thus $GH$ fixes $z$ on both sides and $HG$ fixes $w$ on
both sides. An idempotent power of $GH$ must have full rank $q$,
as a further reduction would give a smaller factorization of $x$
by composing the outside rectangles. Therefore $q\le p$.
The other power gives $p\le q$. Both $G$ and $H$ have full rank
on this common size and, where applicable, zero scalar exponent.
They are identities, giving $z=w$. This argument applied to
$x=y$ proves independence.

For the converse, if $z=w$ take $g=ae'$ and $h=db$. Equation
(1) follows directly from the return equations. Finally any
sequence of proper selections terminates. If its terminal diagram
had a smaller factorization that would itself give a selection.
Alternatively, compare this possibly nonminimal factorization to
a minimal one by the same $G,H$ argument. That argument uses
only the absence of a further reduction at either endpoint.
This proves the algorithm as well. $\square$

One cannot restrict the algorithm to decrementing the degree by
two. For example take a pair matching on nine points per row with
top pairs
$$
           (1,8),(2,7),(3,6),(4,5)
$$
and bottom pairs
$$
           (1,2),(4,9),(5,8),(6,7).
$$
The remaining points $9$ on top and $3$ on the bottom are joined.
Selecting all displayed pairs works even in $K_9$. The return
overlay has the single path $9,4,5,8,1,2,7,6,3$. Selecting just
one pair per face would require adjacent pairs. The only upper
candidate is $(4,5)$, disjoint from both lower candidates, so the
return would lose rank.

## A finite sum for the number of classes

Call a diagram **primitive** here if the only selection passing (2)
is the empty one. Let $\mathcal R_q$ be the finite collection of
nonempty pairs of row patterns for a proper selection on $q$
points per row. Build this collection independently of any input.
Use allowed disjoint noncrossing blocks, the interval rule, the
equal exposed counts, and (2). Here a pair of row patterns is
nonempty when at least one block is selected.

For $H\subseteq\mathcal R_q$ combine all the specified blocks,
counting repeats just once. If two distinct blocks on one face
share a vertex or cross, set $F_q(H)=0$. Otherwise let $d$ be the total
number of points in this union, summed over both faces. Put
$$
 F_q(H)=
 \begin{cases}
 C_{q-d/2}&(K,J),\\
 \displaystyle\sum_{j=0}^{\lfloor(2q-d)/2\rfloor}
                 \binom{2q-d}{2j}C_j &(M),
 \end{cases}\qquad
 C_j=\frac1{j+1}\binom{2j}{j}.
$$
In the pair cases $d$ is even. Then define
$$
                      P_q=\sum_{H\subseteq\mathcal R_q}
                                  (-1)^{|H|}F_q(H).             \tag{3}
$$
Use each family's own patterns. The numbers of distinct natural
classes for $n>0$ are
$$
 \begin{array}{c|l}
 K_n \text{ at each fixed exponent }m
      &\displaystyle\sum_{1\le q\le n,\ q\equiv n\ (2)}P_q\\
 J_n  &\displaystyle\sum_{0\le q\le n,\ q\equiv n\ (2)}P_q\\
 M_n  &\displaystyle\sum_{0\le q\le n}P_q .
 \end{array}                                                     \tag{4}
$$
At degree zero there is one class per allowed exponent.

To verify (3), every selected arc has all points inside it already
specified by its own pattern. In a consistent union no unused
point can lie under a selected arc. Thus any noncrossing completion
on the remaining boundary points is legal, even if it surrounds
an entire selected arc. These completions give $F_q(H)$ by the
Catalan count and, for $M$, choosing which points are paired.
The inclusion-exclusion principle gives precisely the primitive
count.

Every primitive object of any size listed in (4) occurs.
For $K_n$ use the [two-position embeddings](PRIMARY.md) to
embed every positive size of the same parity. Size zero cannot
split off from a nonempty square in $K_n$ since gluing two complete
rows of pairs makes a circle. For $J_n$ one can use the reflected
half as the return half, erasing all circles. For $M_n$ one can
pad both sides with singletons. Uniqueness of the primitive form
now proves (4).

The [usual isomorphism](https://arxiv.org/pdf/1404.2359v3#page=41) of planar partition degree $n$ with Jones
degree $2n$ transports both the test and the $J$ count to planar
partitions. No independent second count is needed.
