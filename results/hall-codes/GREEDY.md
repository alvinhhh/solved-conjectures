# When does one subgroup series count all codes?

Let $G$ be a finite abelian group and let $\varnothing\ne A\subseteq G$.
For $H\le G$ let $A_H$ be its image in $G/H$. Write $\mathcal C_H$
for the family of all $B\subseteq G/H$ containing $0$ for which
$A_H\oplus B=G/H$, where $\oplus$ means unique representation.
Write $N_H=|\mathcal C_H|$. For a symmetric generating set containing zero,
these are precisely the perfect codes through zero for the closed
neighborhood $A_H$.

Two subgroups, both written back in $G$, govern the answer. Let
$\pi_H:G\to G/H$ be the quotient map, and put
$$
 P(H)=\pi_H^{-1}\bigl(\operatorname{Per}(A_H)\bigr),\qquad
 J(H)=\pi_H^{-1}\Bigl(\bigcap_{B\in\mathcal C_H}\operatorname{Per}(B)\Bigr).
$$
Here $\operatorname{Per}(X)=\{g:X+g=X\}$. The intersection over the empty
family is the full group. Normalizing at zero does not change the common
period group since a translate has the same periods. Nontrivial common
periods of complements occur in the uniformly periodic condition of
[Fan and Zhang, p. 3](https://arxiv.org/pdf/2408.12901#page=3).

## The criterion

Consider a subgroup series
$$
 H_0<K_1<H_1<\cdots<K_t<H_t=G .
$$
Allow $t=0$. Require $H_0\le P(0)$, and for each $i$ require that
$A_{H_{i-1}}\to A_{K_i}$ is injective and $H_i\le P(K_i)$.
The initial subgroup may be zero. These hypotheses allow partial period
groups at every step. For generating neighborhoods containing zero, the
full period convention gives the series in
[Wang, Serra, Xu and Zhou, Definition 1.1](https://arxiv.org/pdf/2403.02205v1#page=4)
after relabeling. The terminal equality allowed there would make the
preceding generating image a singleton, impossible in a nontrivial quotient.

Write $s_H=|G/H|/|A_H|$ for the size of each complement when one exists.
The series supplies the lower bound
$$
 N_0\ \ge\ [H_0:0]^{s_{H_0}-1}
       \prod_{i=1}^t [H_i:K_i]^{s_{H_i}-1}.                    \tag{1}
$$
In particular all these sizes are integers whenever a series exists.

**Theorem.** At most one series makes (1) an equality. To determine
whether there is such a series, start at $H_0=P(0)$. At a current
subgroup $H\ne G$, take $K=J(H)$, then $L=P(K)$. If $H<K<L$ fails,
there is no sharp series. Otherwise append $K,L$ and continue at $L$.
Reaching $G$ gives the unique sharp series. It is then the unique
maximizer of (1), even among series using partial period groups.

This tests exactness intrinsically. In general, finding $J(H)$ may require
finding complements. The test makes no assertion about computational cost.

## Proof

Identify a subset of $G/H$ with its full inverse image in $G$.

**Injective projection.** If $H\le K$ and $A_H\to A_K$ is injective,
then $\mathcal C_K$ consists exactly of the $K$-invariant members of
$\mathcal C_H$. Indeed each element of $A_K$ corresponds to a single
element of $A_H$, and membership of the complementary summand in an
invariant set depends only on its image modulo $K$. Thus
$$
 N_H\ge N_K,\qquad N_H=N_K\ \Longleftrightarrow\ K\le J(H).      \tag{2}
$$
Conversely, if $\mathcal C_H$ is nonempty then projection to $J(H)$
is injective on $A_H$. A difference of two different elements in the
kernel would be a nonzero period of a complement, giving two
representations of the first element since the complement contains zero.

**Period projection.** Let $K\le L\le P(K)$. The set $A_K$ is the full
preimage of $A_L$. In a complement at $K$, at most one point can occur
over each point of $G/L$, since two would give overlapping translates
of $A_K$. The projection is a complement at $L$, since these translates
are unions of full fibers. Conversely any section of a complement at
$L$ gives a complement at $K$. In the fiber of zero we must take zero.
The other choices are independent. Hence, if $N_L>0$,
$$
 N_K=[L:K]^{s_L-1}N_L .                                        \tag{3}
$$
If $N_L=0$, then $N_K=0$ as well. For **strict** $K<L$ with
$N_L>0$ we also have $J(K)=K$. Given $x\notin K$ we can
choose a section missing $x+K$. This is automatic over zero or an
unoccupied fiber, and otherwise a different point is available in its
fiber. A period would carry zero into the section. This includes the
case $s_L=1$.

At $G$ the count is one. Reading the series backwards proves positivity
at every stage, (1), and sharpness exactly when all the inequalities
(2) are equalities. Every such equality forces
$K_i=J(H_{i-1})$, since the two finite nested families then coincide
and the strict period step gives $J(K_i)=K_i$. Each period step must use
the entire period group. Indeed, if $H_i<P(K_i)$, then $A_{H_i}$ has
a nontrivial period, so the section argument gives $J(H_i)=H_i$.
Here a complement at $H_i$ projects to one at $P(K_i)$. This precludes
a further strict sharp injection. At the terminal stage $H_i=G$
already. The same reasoning forces $H_0=P(0)$.

Conversely, at any successful strict step of the proposed test,
$K=J(H)$ is proper, so $\mathcal C_H$ is nonempty. Thus the injection
condition holds automatically and (2) is an equality. All other
conditions follow by construction. Strict growth ensures termination.
This proves the criterion. More precisely the fraction of all codes
accounted for by a given series is exactly
$$
 \prod_{i=1}^t\frac{N_{K_i}}{N_{H_{i-1}}},
$$
the product of the fractions retained in the injective projections.

## Two series can both miss the answer

For distinct odd primes the rectangle below, up to translation and
choice of coordinates, and two complements with no common nonzero
period occur in [Fan and Zhang, Proposition 5.2](https://arxiv.org/pdf/2408.12901v1#page=14).
See also [Cordero, Propositions 5.8–5.9](https://arxiv.org/pdf/2301.13566v1#page=19).
Here we describe all complements for coprime odd side lengths by two
series families and count their union.

Let $r,s>1$ be coprime odd integers. In
$G=\mathbb Z_{r^2}\times\mathbb Z_{s^2}$ take $A$ to be the product of
the centered consecutive intervals of lengths $r,s$. Thus $G$ is
cyclic and $A$ is symmetric, generating, contains zero and is aperiodic.
Consider two series, beginning with the injection kernels
$r\mathbb Z_{r^2}\times0$ and $0\times s\mathbb Z_{s^2}$ respectively.
For the first, take the whole first factor as the next subgroup, then
append $\mathbb Z_{r^2}\times s\mathbb Z_{s^2}$ and $G$. Interchange
the factors for the second. The bounds are $r^{s-1}$ and $s^{r-1}$.

In fact these families together give all normalized complements, with
a single common member. On any horizontal row of a tiling, the active
centers give a partition of a circle into consecutive intervals of
length $r$, so their first coordinates are a whole residue class
modulo $r$. If this class is the same on every row, the centers lie on
the $r$ prescribed vertical lines of first coordinate divisible by $r$.
On each of those lines the second coordinates form an independent
residue class modulo $s$. The choice on the zero line is forced.
If the class changes, some two consecutive rows have different classes,
so no rectangle crosses that seam. Every vertical line is then partitioned
into intervals of length $s$ with that common boundary. Thus all second
coordinates are congruent modulo $s$. The two descriptions intersect
exactly in the product subgroup. Consequently
$$
 N_0=r^{s-1}+s^{r-1}-1.
$$
Also $J(0)=0$. In the family with second coordinates divisible
by $s$, shift the first-coordinate class on just one nonzero occupied
row by one. Its period group is precisely $r\mathbb Z_{r^2}\times0$,
since the distinguished row has a uniquely occurring residue class and
there are more than two rows. Interchanging the factors gives a
complement with the other period group. Hence no sharp series exists.
For $(r,s)=(3,5)$ the two bounds are 81 and 25, against 105 codes on 225
vertices.
