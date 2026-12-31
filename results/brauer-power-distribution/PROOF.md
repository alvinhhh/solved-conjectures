# Power profiles of Brauer diagrams

Let $B_n$ be the set of all perfect matchings of two rows of $n$
labelled points. There is no planarity condition. In a product
stack the left factor above the right and delete middle circles.
We study repeated powers of **one** diagram. The enumeration question
in [rStation paper 158, §10](https://rstation.ai/problems/math/papers/158)
asks about the number of elements of each index. We give a coefficient
formula for $B_n$, retaining the period and the circles as parameters.
The planar Jones case of the enumeration question stays separate.

## Statement

The rank of a matching counts its top-to-bottom strings. Write
$r_j$ for the rank of $D^j$ and $e_j$ for the number of circles
discarded in forming this power from $j$ copies of $D$, including
$r_0=n$ and $e_0=e_1=0$. This is the usual twisted product with
initial exponent zero. Use
$$
 h_j=(r_j-r_{j+1})/2\quad(j\ge0),\qquad
 a_j=h_{j-1}-h_j,\qquad b_j=e_{j+1}-2e_j+e_{j-1}\quad(j\ge1).
$$
Let $s$ be the stable rank and let $d$ be the eventual value of
$e_{j+1}-e_j$. Write $\lambda$ for the cycle type of the permutation
on the stable through strings, defined below. Put
$z_\lambda=\prod_{\ell\ge1}\ell^{m_\ell}m_\ell!$ for the
multiplicities $m_\ell$ of parts of $\lambda$, with $z_\varnothing=1$.

**Profile formula.** For $n>0$ the possible parameters are exactly
a partition $\lambda$ of $s$ and finitely supported integer sequences
satisfying
$$
   n=s+2\sum_{j\ge1}j a_j,\qquad 0\le b_j\le a_j.
$$
If $s=0$ we require $b_J>0$ at the last $J$ with $a_J>0$.
The number with these data is
$$
 \frac{n!}{z_\lambda}
 \prod_{j\ge1}
 [w^{a_j}]\left\{(1-w)^{-r_j}
 \frac{L(w)^{b_j}}{b_j!}\right\},
 \qquad
 L(w)=-\tfrac12\log(1-w),\qquad
 r_j=s+2\sum_{k>j}(k-j)a_k .                                  \tag{1}
$$
Only factors with $a_j>0$ need be taken. In particular
$d=\sum_j b_j$. In degree zero just the empty matching occurs.

The first rank plateau is $J=\max(\{j:a_j>0\}\cup\{0\})$.
The positive semigroup index is $\max(1,J)$ and the period is the
least common multiple of the parts of $\lambda$, taken as one for
the empty partition. The index here is the first positive power
from which the sequence is periodic.

**Cumulative formula.** Define polynomials in $z$ by
$P_0=P_1=1$ and $P_{i+1}=P_i-z^2P_{i-1}$ for $i\ge1$.
For $i\ge0$, put $Q_i=P_i/P_{i+1}$. The following is an identity
of formal power series.
$$
 \sum_{n\ge0}\frac{z^n}{n!}
 \sum_{\substack{D\in B_n\\ J(D)\le i}}
 v^{d(D)}\prod_{\ell\ge1} y_\ell^{m_\ell(D)}
 =
 Q_i^{\,v/2}\exp\!\left(\sum_{\ell\ge1}
 \frac{y_\ell(z Q_i)^\ell}{\ell}\right).                       \tag{2}
$$
In particular for $i\ge1$ the number with index at most $i$ is
$$
 n!\,[z^n]\frac{\sqrt{P_iP_{i+1}}}{P_{i+1}-zP_i}.             \tag{3}
$$
For exact index $i>1$ subtract the preceding cumulative count.
For exact index one use (3) as it stands, since it includes the units.
To impose period dividing $p$, set $y_\ell=1$ for $\ell\mid p$
and zero otherwise. Divisor inversion then gives exact periods.
Conditional on specified power ranks and circle counts, the stable
type has the distribution of the cycle type of a uniform permutation
of $s$ letters, by (1).

The range of the rank sequences and the period interpretation
were obtained in [rStation paper 158, §§3–4 and 7](https://rstation.ai/problems/math/papers/158).
Our object here is the joint count, including the circle sequence.
For the underlying twisted product see
[Dolinka and East](https://arxiv.org/abs/1510.08666).
The [asymptotic consequences](LIMITS.md) concern uniform sampling
from all $(2n-1)!!$ matchings.

## Reducing a diagram to its rank

A rectangular matching $u:n\to r$ has $n$ points above and $r$
below. When it has rank $r$ each lower point has a string to the top.
Use $c$ for one discarded circle when retaining the count.
Factor a rank-$r$ diagram $D$ as
$$
          D=u v,\qquad u:n\to r,\quad v:r\to n.
$$
Both factors have rank $r$ and no stored circles. Each of the $r!$
ways of numbering the through strings gives one such pair.
Write $vu=c^b F$ with $F\in B_r$. In $u F^k v$ both exterior halves
carry every incident string to a distinct exterior point. No circle
is created by either attachment, and the middle diagram can be read
back. Thus for every $k\ge0$
$$
        r_{k+1}(D)=r_k(F),\qquad
        e_{k+1}(D)=k b+e_k(F).                                \tag{4}
$$
Consequently $a_1=h_0(D)-h_0(F)$ and $b_1=b$. The sequences
for $F$ are those for $D$ with their first terms deleted.

Iterate while $r<n$. The terminal diagram is a permutation on $s$
points. This proves eventual constancy of the increments, finiteness
of both sequences and the rank and circle formulas by summation.
It also shows why the positive index and period have the stated
values. Each reduction shifts the first rank plateau back one place,
and after the last reduction the powers of the terminal permutation
are periodic starting from power zero. The attachments are injective,
so no period is lost. A power before the plateau cannot recur by
strict rank loss.

For clarity, the cycle type does not depend on any choices.
At two sufficiently late consecutive powers the upper and lower
through sets are fixed. Compare their bijections by following the
second from top to bottom and the inverse of the first back to the
top. This gives a permutation of the stable top set. For a permutation
diagram the result is that permutation. Equation (4) and its stack
realization transport this comparison through $u$ by relabeling,
since the identical lower attachment cancels. Induction proves
both the assertion on stable sets and the equality of cycle types
with the terminal permutation.

## Counting the inverse operation

Fix the labelled $F\in B_r$ of rank $t$. Count pairs $(u,v)$
with $v u=c^b F$ and with $n$ labelled points on that internal row.
In the middle of $vu$ we see paths joining the prescribed endpoints
of $F$, and $b$ alternating circles. The edges alternate between
$v$ and $u$.

* Each of the $t$ strings between rows uses an odd positive number
  of middle points. Its exponential series is $z/(1-z^2)$.
* Each of the $r-t$ same-row pairs uses an even positive number.
  Its series is $z^2/(1-z^2)$. Fix one endpoint of each such pair
  as the first when reading the middle labels.
* A circle on $2k$ labelled points has $(2k)!/(2k)$ possibilities.
  Start at any of its $2k$ points and follow the $v$ edge first,
  so there are exactly $2k$ descriptions of it. This includes two
  parallel edges when $k=1$. Thus the series for $b$ unordered
  circles is $L(z^2)^b/b!$.

For each assigned set of labels a path has exactly one construction
per ordering of those labels. Conversely the resulting edges specify
both halves with all exterior points connected to the middle, as
required. Allocating the labels by multinomial coefficients gives
$$
 n![z^n]\frac{z^{2r-t}}{(1-z^2)^r}\frac{L(z^2)^b}{b!}
 =
 n![w^{(n-2r+t)/2}]\,(1-w)^{-r}\frac{L(w)^b}{b!}.
$$
Here $(n-2r+t)/2=a_1$. The coefficient vanishes for $a_1<b$.
For $a_1\ge b$ it is positive if $r>0$ or $b>0$.
For $r=b=0$ it requires $a_1=0$, impossible at a reduction of
positive size to zero. Hence exactly the stated last-term restriction
is needed. Conversely starting with a permutation of type $\lambda$,
each required lift has a positive number of choices. The specified
ranks decrease strictly before the last lift in the forward
reduction order, because $h_j=\sum_{k>j}a_k$.

On summing over all $F$ of the remaining profile, divide the pair
count by $r!$ for the factorizations of each $D$. Relabeling the
intermediate row changes $F$ by permutation conjugation, which
preserves all the data summed over. The factorials telescope, ending
with $s!/z_\lambda$ terminal permutations. This proves (1).

## Summing over the rank drops

Introduce an additional weight $u^{h_0(D)}$ on the left of (2)
and denote the resulting series by $G_i(z,u)$, with $v$ and the
$y_\ell$ left implicit. Only permutations contribute for $i=0$.
The labelled cycle formula gives
$$
 G_0(z,u)=\exp\!\left(\sum_{\ell\ge1} y_\ell z^\ell/\ell\right).
$$
For $i\ge1$ use the same factorization once, now allowing $r=n$.
In this case $F$ is a permutation of the same type, $a_1=b_1=0$,
and the lift count after division is one per permutation.
Put $T=z^2u$. Since $n=r+2(h_0(F)+a_1)$, the sum over $a_1,b_1$
for a fixed $F$ contributes $(1-T)^{-r}\exp(vL(T))$ in addition
to $z^r T^{h_0(F)}$ and the weights carried by $F$. Hence
$$
 G_i(z,u)=(1-T)^{-v/2}G_{i-1}\left(z/(1-T),T\right).
$$
Starting at $(z_0,u_0)=(z,1)$ the substitutions give
$$
 z_k=zP_k/P_{k+1},\qquad u_k=z^{2k}/P_k^2.
$$
Indeed $P_k^2-P_{k-1}P_{k+1}=z^{2k}$ for $k\ge1$ by induction.
Thus the prefactors telescope to $(z_i/z)^{v/2}$, interpreted by
their series with constant term one. Substitution in $G_0$ gives
(2), and taking all markers equal to one gives (3).
