# Rank under equivalence for both codes from Krotov's projective tiling

[Result](README.md) · [First tiling](PROOF.md) · [Lean theorems](../../lean/KrotovTwoConstruction.lean)

Let $F$ be a finite field of order $q\ge4$, and let $m\ge5$.
Write the ambient space as $S=F^m\times F^m$. Indices are cyclic modulo $m$,
and $e_i$ denotes the $i$-th coordinate vector. Define

$$
 v(y)=(h(y),y),\qquad h(y)_i=\begin{cases}y_i&y_{i+1}=0,\\0&y_{i+1}\ne0.\end{cases}
$$

Set $V=\{v(y):y\in F^m\}$. For each $i$, let $P_i\subset F^m$ consist of
the vectors supported on $\{i-1,i,i+1\}$ whose entry at $i+1$ is nonzero.
Set

$$
 U=\{(x,0):x\notin\bigcup_iP_i\}
   \ \cup\ \bigcup_i\{(x,x_{i+1}e_i):x\in P_i\}.
$$

These are the displayed tiles in [Krotov, Theorem 2](https://arxiv.org/abs/2207.00105v2),
with the plane indexed by its middle coordinate. This change of index explains
the vertical shift $e_i$ here, compared with $y_{i+1}$ in the paper.

Choose one nonzero representative from each one-dimensional subspace contained
in $U$, and call the resulting columns $M_j$, $j\in J$. The first code is

$$
 C_U=\{w\in F^J:\sum_jw_jM_j\in V\}.
$$

Interchange $U,V$ to obtain the second code $C_V$. In either case, the result is:

* The length is $N=|J|=(q^m-1)/(q-1)$.
* Every code obtained by permuting coordinates and independently permuting
  the symbols in each coordinate has affine span $F^J$, hence rank $N$.
* If $D$ is any such equivalent code, $G$ is any abelian group, and
  $f_j:F\to G$ satisfy $f_j(0)=0$ and
  $\sum_j f_j(w_j)=0$ for every $w\in D$, then every $f_j$ is zero.

No additivity of the functions $f_j$ is assumed. Symbol permutations may move zero.

## Representatives and length

Both tiles contain zero and are closed under scalar multiplication. For $V$,
this follows directly from its formula: multiplication by a nonzero scalar
preserves the zero pattern of $y$. The conditions defining the planes $P_i$
have the same property, so $U$ is also closed under scalar multiplication.

The map $y\mapsto v(y)$ is injective. To count $U$, first note that the $P_i$
are pairwise disjoint. If $x\in P_i\cap P_j$ with $i\ne j$, its nonzero
entry at $i+1$ forces $j=i+1$ or $i+2$; the symmetric argument forces
$i=j+1$ or $j+2$. Thus a cyclic shift of length $2,3$, or $4$ fixes $i$,
which is impossible when $m\ge5$. Hence each $x\in F^m$ gives exactly one
point of $U$: leave its vertical component zero if it lies in no plane,
otherwise apply the unique prescribed shift. Consequently $|U|=|V|=q^m$.

For either tile $T$, index the columns by the lines $L=F x$ with
$x\in T\setminus\{0\}$, choosing a nonzero $r_L\in T\cap L$. Scalar closure
implies that every nonzero point of $L$ lies in $T$. The map

$$
 (L,a)\longmapsto a r_L,\qquad a\in F\setminus\{0\},
$$

is a bijection onto $T\setminus\{0\}$. Thus $N(q-1)=q^m-1$, proving the
length formula. This construction and the cardinality calculation are formalized.

## Tiling and one-perfectness

Let $H=F^m\times\{0\}$. The addition map $H\times V\to S$ is a bijection:
the vertical coordinate determines $y$, then the horizontal coordinate
determines the point of $H$. We use full affine $F$-planes here and exhibit the change of variables on each plane. Partition $P_i$ by $x_{i+1}=\gamma\ne0$ into
the affine planes $L_{i,\gamma}$, with free coordinates $i-1,i$.

For $x\in L_{i,\gamma}$ and $y\in F^m$, put

$$
 y'=y-\gamma e_i,\qquad x'=x+h(y)-h(y').
$$

Changing $y_i$ affects only horizontal entries $i-1,i$. Thus
$x'\in L_{i,\gamma}$, and

$$
 (x,0)+v(y)=(x',\gamma e_i)+v(y').
$$

This change of variables is invertible: recover $y=y'+\gamma e_i$, then
$x=x'-h(y)+h(y')$. Replacing each plane $L_{i,\gamma}\times\{0\}$ by its
prescribed vertical translate preserves its addition image with $V$, including
uniqueness. The planes are disjoint, as proved above. Their old addition
images are also disjoint because $H\times V\to S$ is bijective. Replacing all
of them therefore gives a bijection $U\times V\to S$.

For the first orientation, decompose the syndrome of an arbitrary word uniquely
as $u+v$, with $u\in U,v\in V$. The representative property makes $u$ the
syndrome of exactly one word $b$ of Hamming weight at most one: $b=0$ when
$u=0$, and $b=a e_j$ otherwise. Subtracting $b$ gives a codeword. Conversely,
any codeword at distance at most one supplies such a decomposition and hence the
same $b$. This proves one-perfectness. The reversed orientation is identical.
This section is a written proof; the Lean files do not formalize tiling or
Hamming-distance perfectness.

## Two disjoint spanning sets of directions in $U$

For $t\in F$, consider

$$
 R_i(t)=(t e_i+e_{i+1},e_i)\in U.
$$

For two distinct values $s,t$, subtraction yields
$R_i(s)-R_i(t)=((s-t)e_i,0)$. These differences give every horizontal axis.
Subtracting the horizontal part of each $R_i(s)$ then gives every vertical
axis. Therefore the directions $R_i(s),R_i(t)$, as $i$ varies, span $S$.

The quantity

$$
 \frac{\sum_i x_i}{\sum_i y_i}-1
$$

equals $t$ on every nonzero multiple of $R_i(t)$. Thus a direction from one
slope cannot be a direction from another. Choose four distinct slopes; the
first two give one spanning set of directions and the other two give a disjoint
spanning set. Any column family covering all nonzero points of $U$ by scalar
multiples therefore has two disjoint sets of column indices, each spanning $S$.

## Two disjoint spanning sets of directions in $V$

Fix a coordinate $p$. Define the homogeneous weight

$$
 W_p(x,y)=\begin{cases}y_p&x=0,\\\sum_i x_i&x\ne0.\end{cases}
$$

For nonzero $c\in F$, let its family consist of the directions in $V$ having a point
with weight $1$ whose vertical coordinates equal $c$ outside at most two
positions. Each direction has at most one weight-$1$ point. If two distinct
parameters $c,d$ had a common direction, their normalized vertical vectors
would be equal. Since $m\ge5$, some coordinate lies outside the union of the
two exceptional pairs, forcing $c=d$. The families are disjoint.

Each family spans $S$. To see this, choose another nonzero $d\ne c$.
Take the dense vertical vector with entry $1$ at $p$ and entry $c$ elsewhere.
Its horizontal part is zero, and it lies in the family. Replacing the entry at
any $i\ne p$ by $d$ gives another such point; subtraction gives the vertical
axis at $i$. The original dense vector then supplies the remaining vertical
axis at $p$. Finally take $y_{i+1}=0$, $y_i=1$, and $y_k=c$ elsewhere.
Its horizontal part is exactly $e_i$, its weight is $1$, and it has at most
two exceptional vertical entries. Subtracting its vertical component gives the
horizontal axis at $i$. Choose two distinct nonzero parameters for the two
disjoint spanning families. This is possible since $q\ge4$.

## Why two spanning blocks eliminate every normalized check

Let $M:J\to S$ be any finite column family with disjoint spanning blocks
$A,B\subseteq J$. Let $T\subseteq S$ contain zero and generate the additive
group of $S$. Put $H(w)=\sum_jw_jM_j$ and $C=H^{-1}(T)$. Suppose that
$f_j:F\to G$ are normalized at zero and their total vanishes on $C$.

If $u,v$ vanish on $B$ and $H(u)-H(v)\in T$, choose a word $b$ supported
on $B$ with $H(b)=-H(v)$. Such a word exists because $B$ spans. Both
$u+b$ and $v+b$ are codewords. Their supports split across $B$ and its
complement, so normalization gives

$$
 \sum_jf_j(u_j)+\sum_jf_j(b_j)
 =\sum_jf_j(v_j)+\sum_jf_j(b_j).
$$

Cancel the common total to obtain equality of the totals on $u,v$.

This comparison extends to every syndrome difference in the additive subgroup
generated by $T$. The zero and inverse steps are immediate. For an addition
of two permissible differences, insert an intermediate word supported on $A$
with the required intermediate syndrome; it vanishes on $B$, because the
blocks are disjoint. Transitivity gives the addition step. As $T$ additively
generates $S$, comparison holds for every pair $u,v$ vanishing on $B$.
Compare a single-coordinate word at $j\notin B$ with zero to conclude
$f_j(a)=0$. For $j\in B$, interchange the blocks and use $j\notin A$.

The tiles additively generate $S$: scalar closure implies that their additive
closures contain their linear spans, and the spanning families above show that
these linear spans are $S$. Thus the criterion applies in both orientations.

## Arbitrary equivalences and full affine rank

Write an arbitrary equivalence as

$$
 \Phi(w)_{\sigma(j)}=\pi_j(w_j),
$$

with a coordinate permutation $\sigma$ and arbitrary symbol permutations
$\pi_j$. Let $L$ be the affine span of $\Phi(C)$, and let $P$ be its
direction. The word zero belongs to $C$, so $\Phi(0)\in L$. In the additive
quotient $Q=F^J/P$, define

$$
 g_j(a)=[(\pi_j(a)-\pi_j(0))e_{\sigma(j)}].
$$

These functions are normalized at zero. Their total on a codeword is the class
of $\Phi(w)-\Phi(0)$, which is zero because both points lie in $L$.
The preceding criterion gives $g_j(a)=0$ for every $j,a$. As each $\pi_j$
is surjective, all coordinate directions vanish in $Q$. Thus $P=F^J$, and
the nonempty affine subspace $L$ is all of $F^J$. Its direction has dimension
$N$, proving the rank statement.

The stronger normalized-check assertion also survives equivalence. Given a
check $f$ on $\Phi(C)$, pull it back and normalize by

$$
 g_j(a)=f_{\sigma(j)}(\pi_j(a))-f_{\sigma(j)}(\pi_j(0)).
$$

Its total vanishes on $C$, since the total of $f$ vanishes at every
$\Phi(w)$, including $\Phi(0)$. Hence every $g_j$ is zero. Surjectivity of
$\pi_j$ makes each $f_{\sigma(j)}$ constant, and $f_j(0)=0$ makes it zero.

## Perfectness and the proof boundary

The rank and check conclusions above use only the literal displayed sets;
they do not require a tiling hypothesis. The separate written verification of
tiling and one-perfectness agrees with Theorem 2 and Proposition 1 of the paper.

The Lean files prove the representative construction, both tile cardinalities,
both length formulas, both rank conclusions, and all normalized-check claims.
They do not formalize the tiling assertion, the Hamming-distance definition of
one-perfectness, or aperiodicity. Those properties are not assumptions in the
formal rank and check theorems. This result concerns the two explicit families
from Theorem 2, not all switching constructions mentioned in Remark 1.
