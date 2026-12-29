# A restriction from the reduced denominator

Let $W$ be the omitted set of a [tight embedding](PROOF.md) with
$r=d-k>0$ and $m=d+r$. Its density is $r/m$. Write $b=m/\gcd(m,r)$.
The host is connected and $d\le2k$ by the main proof, so $d\ge2r$.
For **each prime $p$ dividing $b$** the following statements hold.

1. The prime satisfies $pr\le m$.
2. For some $j\ge1$ there is a surjection
   $\pi:\Gamma\to\mathbb Z/p^j$ such that the list of images
   of all directions, with $r$ extra zeros, has equal multiplicities
   on the $p$ lifts of every residue modulo $p^{j-1}$.
3. If $m<p(r+2)$, the equal multiplicities in part 2 hold for a surjection with
   $j=1$. Consequently the host has $p$ equal parts, and each vertex
   has $m/p-r$ neighbors in its own part and $m/p$ in each other part.
   The induced input inherits the upper bounds on these neighbor counts.

In particular, $p=m$ implies $r=1$, as in [the prime case](CUBIC.md).
The restriction also rules out composite parameters. For example,
$k=4$ and $d=7$ would give $r=3,m=10,b=10$, contradicting $5r\le10$.
The factor $b$ in the hypothesis matters. With $k=2,d=4$ we have
$r=2,m=6,b=3$. Only the prime 3 is required in the assertion about
quotients. On $\mathbb Z_3^2$ use steps $\pm(0,1),\pm(1,1)$ and
omit the layer with second coordinate two. This realizes $C_6$ in a
host of odd order.

## Proof

Write $\Gamma=P\oplus Q$ with $P$ the $p$-primary subgroup and
$p\nmid |Q|$. Project $W$ onto $P$ with its multiplicities. The
average multiplicity $|Q|r/m$ is nonintegral since $p\mid b$. Thus
these counts are nonconstant. By finite Fourier inversion on $P$,
some nontrivial character of $P$ has a nonzero sum over that list.
Pull this character back to $\Gamma$, writing it as
$\chi(x)=\zeta^{\pi(x)}$ where $\zeta$ is a primitive $p^j$th root
and the homomorphism $\pi$ is onto. In particular
$\sum_{w\in W}\chi(w)\ne0$.

The covering equation for $1_W$ is
$r 1_W(x)+\sum_{s\in S}1_W(x+s)=r$. Multiply by $\chi(x)$ and sum
over $\Gamma$. Since $-S=S$ and the character is nontrivial,
$r+\sum_{s\in S}\chi(s)=0$. This is the spectral identity of
[Fokam Souop and Bitjoka, Lemma 6.1](https://arxiv.org/pdf/2611.38617v1#page=18).
Let $c_t$ count the entries equal to
$t$ in the padded image list, for $0\le t<p^j$. The polynomial
$\sum c_t X^t$ vanishes at $\zeta$, hence is a multiple over
$\mathbb Q$ of

$$
  1+X^{p^{j-1}}+\cdots+X^{(p-1)p^{j-1}}.
$$

The remaining factor has degree less than $p^{j-1}$. Coefficient
comparison gives exactly the equal multiplicities in assertion 2.
In particular the $p$ lifts of zero each have multiplicity at
least $r$, proving assertion 1.

If $j>1$, some direction must have image not divisible by $p$ since
the directions generate $\Gamma$. For odd $p$ this image and its
negative give two different nonzero classes modulo $p^{j-1}$.
Each uses at least $p$ entries. Thus $m\ge pr+2p$. The same argument
applies to $p=2$ if $j\ge3$.

In the remaining case $p=2,j=2$, the two odd residues together use at
least two entries. If $m<2(r+2)$ we must have $m=2r+2$ since $m$ is
even and both even residues occur at least $r$ times. Now $d\ge2r$
gives $m\ge3r$, so $r\le2$. The choice $r=2$ would give $b=3$.
Consequently $r=1,m=4$. The four residues each occur once, and reduction
modulo two gives the desired surjection. This proves assertion 3.
When $j=1$ all multiplicities in the padded list equal $m/p$ and the
claimed counts follow by removing the extra zeros.

## If the primary subgroup is cyclic

There is a stronger bound when $P$ is cyclic. If $p^e$ is the full
power of $p$ in $b$, then

$$
 p^e r\le m.
$$

Indeed, write $|P|=p^a$ and let $F$ be the ordinary polynomial whose
coefficient at $t$ counts the projections of $W$ equal to $t$ in
$P=\mathbb Z/p^a$. Its value $F(1)=|W|$ has $p$-adic valuation $a-e$,
since $|W|=|Q|p^a r/m$. For $1\le j\le a$, if $F$ vanishes at a
primitive $p^j$th root it is divisible over the integers by
$\Phi_{p^j}$. Their product over all these vanishing indices divides
$F$, since the factors are distinct monic irreducibles. Each contributes
a factor $p$ at 1. Thus there are at least $e$ indices at which the value
does not vanish.

For every such nonvanishing index the preceding argument gives equal
multiplicities on all $p$ lifts **in the same system of projections**,
namely reduction of the fixed $P$ coordinate modulo $p^j$. Let $M_j$
be the multiplicity of zero in the padded list at that level. Then
$M_0=m$, $M_j\le M_{j-1}$ always and $M_j=M_{j-1}/p$ at the selected
indices. Since $M_a\ge r$, this gives the claim. In particular if $b$
is a prime power and that primary subgroup is cyclic, then $b r=m$.
Indeed $br/m$ is a positive integer bounded above by one. Thus in this
case $r$ divides $d$.

### Relation to cyclic multitilings

This bound also follows from [Novikov, Lemma 2](https://arxiv.org/pdf/2111.10796#page=8),
including the case of self-inverse directions. To see the reduction, let
$U$ and $V$ be the multiplicity functions of the padded directions
and of $W$, respectively, projected to the cyclic $P$. Sum the covering
equation over each fiber. Symmetry of the directions gives
$U*V=|Q|r$. Write $|Q|r=tm+c$ with $0<c<m$, possible since $p\mid b$
and $p\nmid|Q|$. Then

$$
 (2U)*(V-t\mathbf 1)=2c .
$$

Novikov allows signed integer multiplicities in the translating function.
Use one nonnegative representative of each projected direction as a
distance, allowing repetitions and zeros. Taking both signs gives twice
the projected direction list, including involutions. In the notation
of that lemma use $d$ distances and parameters $2(m-c),2c$. The central
weight is $2m-2d=2r$, giving the mask $2U$ up to translation. The
denominator $m/\gcd(m,c)$ has $p$-valuation $e$. The necessary
inequality $2m\le 2d+2m/p^e$ is precisely the stated bound. The proof
above uses the same successive multiplicity comparisons directly.

### Why cyclicity matters

The prime-power bound fails for general primary subgroups. For instance,
[Fon-Der-Flaass, Proposition 2](https://doi.org/10.1007/s11202-007-0075-4),
specialized in [Krotov, Proposition 4](https://arxiv.org/pdf/1905.11371#page=12),
gives an equitable partition of the 13-cube with rows $(0,13),(3,10)$.
Here $r=3$, $b=16$, and $16r>m=16$. The host is an abelian Cayley graph
of exponent two. Its large part is connected by
[the strict connectivity argument](COMPONENTS.md), since $13>2\cdot3$.
