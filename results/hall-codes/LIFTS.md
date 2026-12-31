# Maximal families in the ambient group

Use the notation of [the proper subgroup formula](SUBGROUP.md).
Thus $0\in A$, $D=\langle A\rangle<G$, $r=[G:D]>1$, $m=|A|$.
Write $P_D(H)$ for the inverse image in $D$ of the period group of
the tile modulo $H\le D$. For a series $s$ in $D$, write $T_s$ for
its last injection kernel, or zero if there is none. Families are
always normalized at zero.

## The classification

Choose a subgroup $K$ of prime index $p$ in $G$ with $D+K=G$.
Set $U=D\cap K$. Consider the series in $D$ subject to $T_s\le U$.
Equivalently every listed subgroup before the final $D$ must lie
in $U$. For this purpose use the period endpoint
$$
 Q(H)=
 \begin{cases}
 D & \text{if } P_D(H)=D,\\
 P_D(H)\cap U & \text{otherwise}.
 \end{cases}
$$
We call a series **reduced relative to** $U$ if its initial subgroup
is $Q(0)$, each subsequent period step ends at $Q(H)$ for the
kernel $H$ where it starts, and at a stage $E$ its next kernel is
minimal under inclusion among
$$
 E<H\le U,\qquad A_E\to A_H\text{ injective},\qquad H<Q(H).
$$
These are local conditions, with no continuation test.

**Theorem.** The inclusion-maximal families counted in $G$ correspond
bijectively to pairs $(K,s)$ as above with $s$ reduced relative to $U$.
The corresponding series is the lift in [SUBGROUP](SUBGROUP.md).
Each maximal family comes from exactly one series. Every series family
is contained in a maximal one whose size is an integer multiple of its
own. Thus the divisibility conclusion of [MAXIMAL](MAXIMAL.md)
holds also without generation.

## Reading a lift directly from its codes

For any $s$ with $T_s\le U$, let $\mathcal L(s,K)$ be the family of
its lift. For each occupied $D$-coset $X$ of a code $B$, choose any
$b_X\in B\cap X$ and let $C_X=(B-b_X)\cap D$. Every $D$-coset is
occupied, since $A\subseteq D$. Then
$$
 B\in\mathcal L(s,K)\quad\Longleftrightarrow\quad
 B\subseteq K\quad\text{and}\quad C_X\in\mathcal F_D(s)
             \text{ for all }X.                                      \tag{1}
$$
Indeed the equalities $B+H=B+J$ in the
[membership test](MAXIMAL.md) with $H,J\le D$ are exactly the
separate equalities on the $C_X$. Reanchoring at any occupied point keeps zero in the translated
code and preserves each equality, so the choice of anchor is immaterial. At the last injection to $K$, the code modulo $K$
must be a singleton, since the tile there is the whole quotient.
Thus the last test from a subgroup $E$ says $B+E=K$. When the
lift uses $E=U$, this follows from $B\subseteq K$ and occupancy and
implies that containment. When it replaces the last local injection
$E\to T_s=U$, the test is equivalent to containment and $C_X+E=U$
on every coset, exactly the last local test. This proves (1), also
for a local series without injections.

Each $C\in\mathcal F_D(s)$ lies in $T_s$, again by the singleton at
the end, including $C=\{0\}$ when $A=D$. Any such $C$ can be used
on the zero coset, and in every other coset any point of $K$ there
can be the anchor. All these choices are independent. Hence the
union of the codes in $\mathcal L(s,K)$ contains $K\setminus D$
and generates $K$, since translating one exterior point by $U$
still gives exterior points. For two lifts, inclusion therefore
forces inclusion of the final kernels, hence equality by prime
index. For the same $K$, inclusion is equivalent to inclusion of
the local families by (1) and freedom on the zero coset.

## Enlarging an arbitrary series

Restrict a series in $G$ to $D$, deleting collapsed injections
and merging adjacent periods as in [SUBGROUP](SUBGROUP.md). Let
$s$ be its restriction and $J$ the last injection kernel of the
original series in $G$. Choose
any prime-index $K$ containing $J$. We have $D+J=G$ and
$T_s\le D\cap J\le U$. The old family is contained in
$\mathcal L(s,K)$.

To see this last point, take an old code, translate by $-b_X$ and
write $B'$ for the translate and $C=B'\cap D$. At each subgroup
$H$ of the original series,
$$
                  (B'+H)\cap D=C+(H\cap D).                         \tag{2}
$$
This holds at zero. Across an injection $H\to I$, the left side
does not change, and the new right side is sandwiched between
the old right side and the new left side. Across a period step
$I\to L$, one has $L=I+(L\cap D)$ because $L\le I+D$.
Adding $L\cap D$ to both sides establishes (2) at $L$, including
the initial period step from zero. The local injection tests
follow, and the original code lies in $J$. Now apply (1).

Write $d=[G:J]$. By formula (3) of [SUBGROUP](SUBGROUP.md) the
size ratio is
$$
                (d/p)^{r-1}\prod_{i<t} c_i^{(r-r_i)e_i}.
$$
It is an integer, strictly greater than one unless $J=K$ and
every subgroup before $J$ lies in $D$. In that equality case the
series is exactly the lift of $s$. Indeed the last predecessor
$E$ satisfies $E\le U$. If $E<U$, the last local injection
$E\to U$ survives. If $E=U$, it disappears and the preceding
period extends to $D$. These are the two inverse cases of the
lifting construction, with the initial period used if necessary.

## Reduction with the constraint $U$

Any local series under consideration takes the endpoint $D$ when
$P_D(H)=D$, since a full quotient tile permits no further strict
injection. Otherwise its endpoint lies in $Q(H)$. The exchange
and separation arguments of [COMPARISON](COMPARISON.md) and
[MAXIMAL](MAXIMAL.md) work with $Q$ in place of $P_D$ for these
series. Here are the details that ensure the constraint is preserved.

At the last deficient period endpoint $H$, extend it to
$T=Q(H)>H$. Necessarily $T\le U$. For the next injection to $I$
the old period endpoint is $V=Q(I)$. The commuting square has
$S=I+T\le U$ and $S\le P_D(I)$, hence $S\le V$ and
$Q(S)=Q(I)$. If $S=V$, it is strictly below $D$ and the injection
merges with the next one. Otherwise use the new period $S\to V$.
For a nonminimal injection, first split at a smaller qualifying
kernel $H$ and do the same exchange. Here $P_D(H)=D$ is impossible
because there remains a strict injection from $H$ to $I$. In
both cases the membership equalities persist by adding $T$.
The local size gain is $[T:H]^{([I:H]-1)s_S}>1$. For the lifted
families this gain is raised to the power $r$. Iteration ends at a
relative reduced series.

For two relative reduced series with nested local families the
initial groups agree. At each common stage, inclusion of the
projected families forces reverse inclusion of their next kernels,
by the section argument in [MAXIMAL](MAXIMAL.md). This uses only
strictness of the next period. Minimality makes the kernels equal
and $Q$ gives equal endpoints. The two series coincide. Together
with (1) and the strict enlargement just proved, this proves the
theorem.

## Counting optimizers

When a series exists, all maximizing pairs $(s,p)$ in the
[formula for $W_G$](SUBGROUP.md) use the **same prime** $p$ and
the same value of $w_D(s)$. Indeed a tie for distinct primes
$p,q$ would give
$$
           (w_D(s)/w_D(t))^r=(p/q)^{r-1}.
$$
The exponent of $p$ on the left is divisible by $r$ and the one
on the right is not. For each optimizing $s$ the number of
optimizing series above it is
$$
               \frac{[G:T_s+pG]-[G:D+pG]}{p-1}.                     \tag{3}
$$
The numerator counts linear functionals on $G/pG$ vanishing on
the image of $T_s$ but nonzero on the image of $D$. Exactly the
nonzero scalar multiples have the same kernel. Summing (3) counts
both maximizing series and distinct maximizing families.

These families need not be disjoint. More generally, for any
nonempty list of lifts $(s_i,K_i)$ above, put $J=\bigcap_i K_i$
and $\mathcal C=\bigcap_i\mathcal F_D(s_i)$. Their intersection is
empty if $D+J\ne G$ or $\mathcal C$ is empty. In all other cases
its size is exactly
$$
                 |\mathcal C|^r\,(m/[G:J])^{r-1}.                  \tag{4}
$$
Indeed every $C\in\mathcal C$ lies in $J\cap D$. Use one of these
codes on the zero coset. On every other coset there are
$|J\cap D|$ anchor choices and $|\mathcal C|$ local choices,
with each resulting code counted $|D|/m$ times by reanchoring.
This proves (4) by (1). Also $[G:J]\mid m$, since in each coset
of $J\cap D$ in $D$, a tiling by $A$ and $C$ uses exactly
$|J\cap D|/|C|$ points of $A$.

For example, let $G=\mathbf F_2^3$ and $A=D$ a plane. The single
local series has six optimizing lifts. Each of their families
has two codes. Any normalized code has the form $\{0,x\}$ with
$x$ outside $D$, and belongs to three of the six families. They
cover all four codes even though none is sharp.
