# Two longest subgroup series for the same connected circulant

[Wang, Serra, Xu and Zhou, arXiv:2403.02205v1](https://arxiv.org/pdf/2403.02205v1)
define admissible series in Definition 1.1 (p. 4). Lemma 5.2 (p. 22)
claims uniqueness of a longest such series. Here is a counterexample, even
when periodicity at each step means that the specified subgroup is the
**full** group of periods.

[Their Example 3.1, p. 13](https://arxiv.org/pdf/2403.02205v1#page=13)
already illustrates different lengths. Its two displayed codes on 90
vertices give the index sequences $(90,18,6,3,1)$ and $(90,9,1)$.
The issue here is a **tie at maximum length**.

## The graph on 72 vertices

In $\mathbb Z/72$ take the closed neighborhood of zero to be

$$
 A=\{0,1,12,23,25,47,49,60,71\}.
$$

The connection set $A\setminus\{0\}$ is symmetric, contains 1, and has
size $3^2-1$. The graph is simple, connected and noncomplete. In the
table, $d$ denotes the subgroup $d\mathbb Z/72$ of index $d$. Thus a step
from $d$ to $e$ projects residues modulo $d$ to residues modulo $e$.

| Series | $H_0$ | $H_1$ | $H_2$ | $H_3$ | $H_4$ |
|---|---:|---:|---:|---:|---:|
| First | 72 | 36 | 12 | 3 | 1 |
| Second | 72 | 18 | 6 | 3 | 1 |

The image modulo 9 is bijective, so projection to either 36 or 18 keeps
all nine elements distinct. This proves the first injection step, which
is equivalent to (T1) and gives the cardinality equality in (T3).
Modulo 36 the image is the full preimage of $\{0,1,-1\}$ modulo 12.
Modulo 18 it is the full preimage of $\{0,1,-1\}$ modulo 6. Neither
three-point set has a nonzero period in its respective group, so the
first periodic step in each row has exactly the subgroup required in (T2).
Both three-point sets map bijectively to $\mathbb Z/3$. This supplies
the second injection, the full quotient in (T3) and the last periodic
step. The original $A$ is aperiodic. Its period group has order dividing
9 and would have to contain 24 if nontrivial, but $24\notin A$.

The last step cannot be equality. If its initial index were 1, the
preceding strict injection would identify 0 and 1. Hence every step is
strict. Since $72=2^3 3^2$, at most five strict subgroup inclusions are
possible, and admissible length is even. Both rows are longest.

## Even the complement construction can return either row

The following lists $B$ of centers each give $A\oplus B=\mathbb Z/72$,
where the direct sum denotes unique representation.

| Index of period group of $B$ | $B$ |
|---:|---|
| 36 | $0,3,6,9,36,39,42,45$ |
| 18 | $0,3,18,21,36,39,54,57$ |

Their images modulo 12 and 6 respectively are the multiples of 3.
Thus using full period groups of a chosen complement and of the
successive images in Construction 5.1 can produce both rows.
Taking $B=9\mathbb Z/72$ instead produces the shorter series of
indices $(72,9,1)$. This subgroup is its own period group, and $A$
projects onto the whole quotient modulo 9. A choice of a complement
need not maximize length.

In the proof of Lemma 5.2 (p. 23), negation in two different quotient
groups uses two different moduli. Equality of representatives after
lifting to the original group does not imply equality of the moduli.
For instance $12\in A$ has negatives 24 modulo 36 and 6 modulo 18,
both lifted by $60\in A$.

The two rows give $h=(2,1,0)$ with $k=(8,4,1)$ or $k=(8,2,1)$.
The lower-bound expression in Theorem 1.4 evaluates to 27 or 3.
There are exactly 27 distinct perfect codes containing 0, as follows
also from the [counting theorem](COUNT.md). Both numbers are valid lower
bounds here. The counterexample concerns uniqueness of the series and
the resulting ambiguity in choosing parameters.

The [classification of admissible series](OPTIMUM.md) identifies a
canonical choice. In particular, it specifies when the longest series
really is unique.

## The example on 2430 vertices

There is also a tie in [Wang et al., Example 3.2, pp. 13–14](https://arxiv.org/pdf/2403.02205v1#page=13).
Their list of steps, with zero included, is

$$
 A=\{0,\pm1\}+\{0,\pm45\}+\{0,\pm270\}\subset\mathbb Z/2430.
$$

The paper gives the first row and its code. The other two rows use the
same set. The exponent column uses Theorem 1.4 with decreasing
$h=(3,2,1,0)$ and counts powers of three for codes through zero.

| Subgroup indices | $k$ | Exponent |
|---|---|---:|
| $2430,810,270,135,45,3,1$ | $(90,30,15,1)$ | 43 |
| $2430,810,270,27,9,3,1$ | $(90,30,3,1)$ | 31 |
| $2430,162,54,27,9,3,1$ | $(90,6,3,1)$ | 7 |

Write any row as $(2430,x,y,z,w,3,1)$. The 27 sums are distinct
modulo $x$. The three choices of the last summand give the subgroup
of order three there. Modulo $y$ the remaining nine sums stay
distinct even after projection to $z$, where $\{0,\pm45\}$ is the
subgroup of order three. Modulo $w$ the remaining three points map
bijectively to the residues modulo 3. The starting set is aperiodic
since $810\notin A$. The images modulo $y$ and $w$ likewise omit
$y/3$ and $w/3$ respectively. In each case a nontrivial stabilizer
would have order dividing the size of the image, a power of three,
and would contain the element just excluded. This proves fullness of
the indicated periods. Each periodic step decreases the image size
by a factor of at least three, so six is the maximum length.

For each row take the set of centers

$$
 B=\{3u+zv+xt: 0\le u<w/3,\ 0\le v<y/z,\ 0\le t<2430/x\}.
$$

These are integer indices. Modulo $w$ the multiples of 3 complement
$\{0,\pm1\}$. The same representatives give a section modulo $z$.
Taking its full inverse image modulo $y$, using those representatives
modulo $x$, then taking the full inverse image in the original group
gives the displayed $B$. In each section all representatives lie in
the first third of the corresponding cyclic group. A nontrivial
subgroup contains a representative in the middle third, so neither
section has a nonzero period. Thus these codes actually return the
three rows under successive full periods. The [distribution by series](DISTRIBUTION.md#the-example-on-2430-vertices)
also separates the two rows with first period 810.

## Arbitrarily many longest series

Let $p$ be any odd prime and $s\ge3$. In
$P\times Q=\mathbb Z/p^2\times\mathbb Z/2^s$ take the graph of $f:P\to Q$.
Put $f(0)=0$ and $f(x)=2^{s-1}$ on the other multiples of $p$. On the
nonzero residue classes modulo $p$, use the constant value $1$ on one
class of each opposite pair, including the class of 1, and $-1$ on its
opposite. This gives a symmetric closed neighborhood containing the
generator $(1,1)$. Its periods form a $p$-group and cannot contain
$(p,0)$, so it is aperiodic.

For every subgroup $0<D<Q$ use

$$
 0 < 0\times D < pP\times D < pP\times Q < P\times Q.
$$

The first projection is injective. Modulo $D$ the function is constant
on each residue class modulo $p$ because $2^{s-1}\in D$. Its graph has
exact period group $pP\times 0$ in $P\times(Q/D)$, since any larger
period group would contain $P\times0$ and the function modulo $D$ is
nonconstant. The next image projects bijectively to $P/pP$, giving the
last two steps. Each periodic step in any admissible series is strict by
generation and (T3), and divides the image size by its index, a nontrivial
power of $p$. The product of these indices is $p^2$, so there can be at
most two such steps. These are $s-1$ distinct longest series.

## Verification

[HallSeries.lean](../../lean/HallSeries.lean) uses quotient residues and
proves the length bound even with the weaker condition of invariance by
the specified subgroup. [HallSeventyTwo.lean](../../lean/HallSeventyTwo.lean)
checks symmetry, aperiodicity, both series, the precise stabilizers and
nonuniqueness. [HallCertificates.lean](../../lean/HallCertificates.lean)
checks that each displayed center list gives 72 pairwise distinct sums
modulo 72 and verifies the center stabilizers. [HallShorter.lean](../../lean/HallShorter.lean) verifies the shorter choice.
[HallCirculant.lean](../../lean/HallCirculant.lean) proves the exact
counts 243 and 27 in the original graph. The passage between cyclic
subgroups and divisors and the infinite family are written arguments.
[series.py](series.py) enumerates the series under both interpretations
of periodicity and independently enumerates the partitions by translates.
