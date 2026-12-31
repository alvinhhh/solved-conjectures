# Exact optimization for a tile in a proper subgroup

Translate the nonempty tile to contain zero and write $D=\langle A\rangle$.
Suppose $D<G$ and put $r=[G:D]$, $m=|A|$. Use the
[series convention](GREEDY.md), allowing partial periods and
requiring both steps in each pair to be strict. Write $N_D,N_G$
for the numbers of normalized complements in the two groups.

For a series $s$ in $D$ let $T_s$ be its last injection kernel.
If there are no injections, take $T_s=0$. Write $w_D(s)$ for its bound.
Consider primes $p$ such that
$$
                           D\not\subseteq T_s+pG.             \tag{1}
$$
The condition refers to the actual inclusion in the ambient group.

**Theorem.** The number of normalized complements in $G$ and the
largest series bound there are respectively
$$
 N_G=m^{r-1}N_D^r,\qquad
 W_G=\max_{s,p\text{ satisfying (1)}}(m/p)^{r-1}w_D(s)^r,      \tag{2}
$$
with empty maximum zero. In particular a series exists precisely
when there is a pair in this maximum. Every series counts at most
$2^{1-r}$ of the codes. Every maximizer stays inside $D$ until its
last injection, whose kernel has prime index in $G$. For each fixed
$s$ only its smallest available prime need be considered.

For the count, the choices in the $r$ cosets of $D$ are independent.
In the zero coset there are $N_D$ choices, and in each other coset
$mN_D$ choices by counting incidences of complements with points.
If $A$ does not tile $D$ there are no choices. This proves the first
formula even in that case.

## Restriction of a series

Let $H_0<K_1<H_1<\cdots<K_t<H_t=G$ be a series in $G$. Necessarily
$t\ge1$, since all periods of $A$ are in $D$. For any subgroup
$H$ put $H'=H\cap D$. The images of $A$ in $D/H'$ and $G/H$
are identified by the natural injection. The periods of the latter
image all lie in $(D+H)/H$, since the image contains zero.
Consequently intersection with $D$ preserves the index of every
period step, and every injection stays injective but may have
equal ends.

Delete injections with equal ends and merge the resulting successive
period steps. This is valid because a period projection does not
change the inverse image of the step set, so adjoining its next
periods just takes a larger period subgroup. It gives a series $s$
in $D$. The complement size is unchanged by each period step, so
merging does not change its contribution to $w_D(s)$.

Write $K=K_t$, $U=K\cap D$ and $d=[G:K]$. Since $A_K$ is the whole
quotient, $D+K=G$ and $d=[D:U]>1$. The last surviving injection
kernel $T_s$ is contained in $U$. In the quotient $G/K$ choose
any prime divisor $p$ of $d$ and a surjection onto $\mathbf F_p$.
Its composite on $G$ is onto on $D$ and zero on $T_s$, proving (1).
Here existence of the surjection follows from the structure theorem
for finite abelian groups.

Let $c_0=|H_0|$, $c_i=[H_i:K_i]$ for $i>0$, and
$r_i=[G:D+H_i]$. Write $e_i$ for the complementary size at $H_i'$
in $D$. The size at $H_i$ in $G$ is $r_i e_i$, since the tile
images have the same cardinality. We have $\prod_i c_i=m$,
$c_t=d$, $e_t=r_t=1$. Thus the original bound is exactly
$$
 \prod_i c_i^{r_i e_i-1}
  =\frac{(m/d)^{r-1}w_D(s)^r}
         {\prod_{i<t} c_i^{(r-r_i)e_i}}.                    \tag{3}
$$
Each positive-index period step is strict and $H_0\le D$.
Consequently the denominator is one precisely when all $H_i$ for
$i<t$ are contained in $D$. Replacing $d$ by a prime divisor only
increases the upper bound, strictly for composite $d$.

## Lifting a series

Conversely choose $s$ in $D$ and a prime $p$ satisfying (1).
A linear functional on $G/pG$ vanishing on the image of $T_s$
and nonzero on the image of $D$ gives a kernel $K$ in $G$ of
index $p$, with $T_s\le U=K\cap D<D$ and $D+K=G$.
The final period step in $s$ says that the image of $A$ is all
of $D/T_s$. Thus $p$ divides $[D:T_s]$ and hence $m$.

If $T_s<U$, end that final period at $U$ instead of $D$ and append
the pair $(K,G)$. This is a strict injection because $K$ projects
onto the nontrivial group $G/D$ and $K\cap D=U$. If $T_s=U$ and
there is an injection in $s$, replace its last pair $(T_s,D)$
by $(K,G)$. The enlarged kernel has exactly the same intersection
with $D$ and therefore preserves injectivity. For a series with
no injections take initial period $U$ and then $(K,G)$, including
when $U=0$. In every case the final period is valid because
$D/U$ maps isomorphically onto $G/K$ and the image of $A$ fills it.
The earlier period and injection tests in $D$ hold unchanged in
$G$ since the relevant kernels lie in $D$.

The lifted series realizes the upper bound in (3) with $d=p$.
This proves (2) and the claims about all maximizers. The fraction
estimate follows from $w_D(s)\le N_D$.

## Examples

For $A=D$ of prime order $p$, a series exists exactly when $D$
has a complement as a subgroup of $G$. When it does, the largest
bound is one and $N_G=p^{r-1}$. For groups of order $p^2$ this
distinguishes the elementary abelian group from the cyclic group,
although their unrestricted tiling counts agree. In particular
the fraction bound is attained for $p=2$ and every $r>1$ by taking
$G=\mathbb Z_2\times\mathbb Z_r$ and $D$ the first factor.
