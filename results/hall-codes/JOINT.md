# When can a single series retain a list of codes?

Let $G$ be finite abelian and let $0\in A\subseteq G$. Let $\mathcal B$
be a **nonempty** collection of normalized complements of $A$. Say it
is compatible if one [series](GREEDY.md) counts all its members.
This asks for one series working simultaneously. The series need not
count any prescribed code outside the collection.

For every subgroup $H$ set
$$
 P(H)=\operatorname{Per}(A+H),\qquad
 Q(H)=\bigcap_{B\in\mathcal B}\operatorname{Per}(B+H),\qquad
 S=\left\langle\bigcup_{B\in\mathcal B} B\right\rangle .
$$
Unlike the operator in the [sharpness test](GREEDY.md), $Q$ uses the
projections of the given codes only. Both operators contain their
argument, are monotone, and are idempotent. For example a period
survives further projection, and $B+Q(H)=B+H$ for every $B$.

## A test using the supplied codes only

**Theorem.** For $A\ne G$ the following two conditions together are
necessary and sufficient for compatibility.

1. $S<G$.
2. No proper subgroup of $G$ is fixed by both $P$ and $Q$.

If they hold there is a simultaneous series with last injection
kernel **exactly** $S$. This is the least possible last kernel.
If $A$ generates $G$, condition 2 alone suffices. For $A=G$ there
is just the one code $\{0\}$ and the series with no injections works.

A test for condition 2 starts at zero and alternates $P,Q$, stopping
as soon as neither enlarges the current subgroup. The result is the
least common fixed point, by monotonicity. This procedure takes at most
$\lfloor\log_2|G|\rfloor$ strict enlargements, with no enumeration of
subgroups or search for additional complements.

**Proof.** At an injection from $H$ to $J$ in a compatible series,
$B+H=B+J$ for every listed code by the
[membership test](MAXIMAL.md). Thus $J\le Q(H)$. Each period step
likewise stays within $P$ of its starting subgroup. Every common fixed
point therefore contains every term of the series. Also the last
injection kernel is proper and contains every $B$, since after this
injection the tile fills the quotient and each projected code consists
only of zero. This proves necessity.

Conversely assume condition 2. We can divide out any subgroup of the
tile periods or of the common code periods at each stage. Every listed
pair remains a tiling in the quotient. Indeed, removing periods of one
summand projects the other injectively and gives a tiling by the two
images. For one pair this is the usual recursive period reduction,
as in the cyclic Hajós factorizations described by
[Cordero, p. 4](https://arxiv.org/pdf/2301.13566v1#page=4).
Here each reduction must work for the whole list.

When $A$ generates $G$, alternate full $P,Q$ starting with $P$.
The result reaches $G$, possibly starting with a zero period.
A strict last $Q$ step to $G$ would make the preceding image of
$A$ a singleton. It contains zero and generates a nontrivial quotient,
which is impossible. Thus these steps themselves give a series.

For general $A\ne G$ suppose also that $S<G$. Necessarily $S\ne0$.
Within $S$ alternate $P(H)\cap S$ and $Q(H)$, starting with the
former at zero. Indeed $Q(H)\le S$ for $H\le S$, since $B+H$ is
contained in $S$ and contains zero. Suppose the procedure stops at
$H\le S$ and put $V=P(H)$. Then $V\cap S=H$ and $Q(H)=H$.
We have $P(V)=V$. Moreover for every $B$,
$$
                     (B+V)\cap S=B+H.
$$
If $x\in Q(V)$, then $x\in B+V$ for any one $B$, so write
$x=y+v$ with $y\in S$, $v\in V$. Now $y$ is a period of every
$B+V$ and hence of each intersection with $S$. Thus $y\in Q(H)=H$
and $x\in V$. This proves $Q(V)=V$, so $V=G$ by condition 2 and
$H=S$.

The first arrival at $S$ cannot be a strict tile-period step
$E\to S$. Otherwise $A+E=A+S=G$, where the latter equality follows
from any listed tiling. Each $B$ would project to a singleton modulo
$E$, contrary to the definition of $S$. Thus the last step is an
injection into $S$. Append the strict period $S\to G$ since $A+S=G$.
Idempotence ensures strict alternation before arrival, apart from
the permitted zero initial period. This constructs the desired series.

The span condition matters. For $A$ a hyperplane in $\mathbf F_2^n$
with $n\ge2$, the complements $\{0,x\}$ for all $x$ outside $A$
pass condition 2 together. The first tile period is $A$ and the next
common period is $G$. The union of those codes spans $G$.

## A sharp Helly bound

For a nontrivial finite abelian group put
$$
           h(G)=\sum_{p\mid |G|}\dim_{\mathbf F_p}G/pG.
$$
**Theorem.** If $\mathcal B$ is incompatible, some nonempty
subcollection of at most $h(G)$ codes is already incompatible.
Thus for cyclic $G$ the number of distinct prime divisors of its
order suffices. This bound is attained for every value at least two
even by symmetric generating aperiodic tiles in cyclic groups.

The bound uses the elementary linear independence argument on the
prime components of subgroups. Compare the proof of
[Domokos and Szabó, Lemma 2.2](https://arxiv.org/pdf/0911.0404#page=2)
for the related Helly problem of empty intersections of cosets. Here
the obstruction is a generating union or a trivial intersection of
period groups in a quotient.

For the span obstruction take a minimal subcollection spanning $G$.
For each member choose a maximal proper subgroup containing all the
others. Its quotient gives a linear functional to some $\mathbf F_p$
that is nonzero on a point of that member. For fixed $p$ the chosen
functionals are independent, by evaluating on the respective points.
This proves the bound in this case.

For a proper common fixed point $H$, the period groups of the projected
codes in $G/H$ intersect trivially. Choose a minimal subcollection
with that property. For each chosen member take an element of prime
order in the intersection of the other period groups, using all of
$G/H$ for an empty intersection. Such an element exists by minimality
and lies outside the omitted period group. The chosen elements of
each given prime order $p$ are linearly independent, by reducing a
relation modulo each member's period group in turn. Their number is
at most the dimension of $(G/H)[p]$, equal to the dimension of
$(G/H)/p(G/H)$ by counting kernel and image of multiplication by $p$.
This in turn is at most $\dim G/pG$. The selected codes still have
$H$ as a common fixed point, so are incompatible.

To see sharpness let $k\ge2$, choose distinct odd primes $p_i$ with
indices taken cyclically modulo $k$, and put
$$
 G=\prod_i\mathbf Z_{p_i^2},\quad
 A=\prod_i I_{p_i},\quad
 M_i=p_i\mathbf Z_{p_i^2},
$$
where $I_{p_i}$ is the centered interval of length $p_i$.
Thus $G$ is cyclic, $h(G)=k$, and $A$ is symmetric, generating and
aperiodic. In the standard complement $\prod_j M_j$, for code $B_i$
add one to coordinate $i+1$ exactly at points with coordinate $i=p_i$.
The result contains zero. It tiles with $A$ since the decomposition
in coordinate $i$ determines the shift before coordinate $i+1$ is
decomposed.

The periods of $B_i$ are exactly the product of the $M_j$ for
$j\ne i$, with zero in coordinate $i$. Indeed translation must
preserve the projection $M_i$ and must carry each occupied row
to a row with the translated shift modulo $p_{i+1}$. The unique
exceptional row has a shift of multiplicity one and the other
shift has multiplicity $p_i-1>1$. Thus the exceptional row is
fixed, and the other coordinate periods are exactly as stated.
The intersection of all these period groups is zero, so the
whole list fails the test at zero.

Omit $B_j$. All remaining codes have period $M_j$ along coordinate
$j$. Remove it and then remove the whole remaining $j$ coordinate
as a tile period, since its interval fills the residue quotient.
The projected $B_{j-1}$ now has no shift. Coordinate $j-1$ can
therefore be removed in the same two steps. Continuing backwards
round the cycle gives a simultaneous series. This proves minimality.
