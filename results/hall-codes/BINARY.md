# The sharp Helly bound for generating binary tiles

In $G=\mathbf F_2^n$ let $0\in A$ generate $G$. For a nonempty
collection of normalized complements, [compatibility](JOINT.md)
means that some single subgroup series retains every member.

**Theorem.** If the collection is incompatible, a nonempty
subcollection of at most $\lfloor(n-1)/2\rfloor$ members is already
incompatible. In dimensions at most four no incompatibility occurs.
For every $n\ge5$ the bound is attained, even with all the supplied
complements linear subspaces. In odd dimensions the examples also
have aperiodic $A$.

The proof uses the periods that first appear upon deleting one code.
It needs more than their linear independence. A period of the tile
after projection by one of these spaces must also use dimensions
outside their sum.

## Removing the common part

Take a minimal incompatible collection of size $k$. By the generating
case of the [joint test](JOINT.md), alternately removing tile periods
and common periods of these $k$ codes stops in a nonzero quotient
$W$ of dimension $l\le n$. In $W$ the image $X$ of $A$ contains
zero, generates $W$ and has no nonzero period. The projected codes
$C_1,\ldots,C_k$ still tile with $X$ and the intersection of their
period groups is zero. No nonempty proper sublist can have the two
operators stuck at any proper subspace of $W$. Such a subspace
would lift to a common proper fixed point for the corresponding
sublist in $G$.

In particular $l\ge5$ if $k=1$. Indeed $|X|$ is a power of two at
least $l+1$. For $1\le l\le4$ this leaves a complement of size at
most two. Size one forces $X=W$ and size two gives a nonzero period
of the complement. Both are impossible. We now suppose $k\ge2$.

## The spaces gained by deleting a member

Put
$$
 P_i=\operatorname{Per}(C_i),\qquad
 R_i=\bigcap_{j\ne i}P_j,\qquad R=\sum_i R_i.
$$
Each $R_i$ is nonzero as otherwise the sublist omitting $i$ would
be stuck at zero. Each is proper since a full code would force $X$
to be a singleton. We have $R_i\cap P_i=0$ and all the other
$R_j$ lie in $P_i$. Thus the sum defining $R$ is direct.

Every nonzero difference in $(X+X)\cap R$ has a nonzero component in
**each** $R_i$. A missing component would put the difference in
$P_i\subset C_i+C_i$, contradicting uniqueness of the tiling.

Call an index small if $\dim R_i=1$. Write $I$ for their set,
$s=|I|$, and $R_i=\langle e_i\rangle$ for $i\in I$. For each such $i$
choose
$$
 v_i\in\operatorname{Per}(X+R_i)\setminus R_i .
$$
This is possible because the codes other than $C_i$ are already
$R_i$-periodic, with period intersection $R_i$. If the tile gained
no period the sublist omitting $i$ would be stuck at $R_i$.

For every $x\in X$ there is a unique bit $\epsilon_i(x)$ with
$$
                x+v_i+\epsilon_i(x)e_i\in X.                    \tag{1}
$$
Existence follows from the choice of $v_i$ and uniqueness from the
difference condition, since $k\ge2$. This bit cannot be constant,
as $X$ is aperiodic and $v_i\notin R_i$.

**Independence claim.** No nonempty set $J\subseteq I$ properly
contained in $\{1,\dots,k\}$ satisfies $\sum_{i\in J}v_i\in R$.

Suppose the sum is $r\in R$. Starting at any $x\in X$ apply (1) once
for each $i\in J$ in fixed order. The difference between endpoint
and start is $r$ plus a sum of the correction bits times their $e_i$.
Its component in any fixed block outside $J$ is constant. If that
component is zero, the entire difference is zero. If it is nonzero,
every component in a small block of $J$ must be nonzero, hence must
equal $e_i$. Either way the correction bit at the first step is
forced independently of $x$, a contradiction.

## The dimension count

Write $U=W/R$ and $d=\dim U$. Choose a linear splitting so that
$W=U\oplus R$. A fiber $X_u$ over $u\in U$ is a subset of $R$.
If there is a small block then $|X_u|\le2$ by the difference
condition. Write $\bar v_i$ for the projection of $v_i$ in $U$.
Equation (1) gives a bijection of the fibers at $u$ and
$u+\bar v_i$, since toggling the indicated bit and adding $v_i$
again returns to the starting point by uniqueness.

**Some blocks are not small.** If $s=0$, then $\dim R\ge2k$.
Equality $l=2k$ would force $W=R$ and every block to have dimension
two. By projection on any block, $|X|\le4$, impossible since $X$
generates and contains zero.

For $0<s<k$, the claim gives $d\ge s$, so
$l\ge s+s+2(k-s)=2k$. Equality would make the $\bar v_i$ for
$i\in I$ a basis of $U$ and all other blocks two-dimensional. Fix
one such block $R_j$. Write $\pi_j$ for its coordinate projection.
Define a linear map $f:U\to R_j$ by $f(\bar v_i)=\pi_j(v_i)$ on
that basis. The sets $\pi_j(X_u)+f(u)$ are identical for all $u$ by
(1). Each has size at most two. This contradicts generation, since
the surjective linear map $(u,r)\mapsto\pi_j(r)+f(u)$ sends $X$ to a
set through zero of size at most two in a two-dimensional space.

**Every block is small.** Here $\dim R=k$ and the claim gives
$d\ge k-1$. Set $T=\langle\bar v_i:i\in I\rangle$. If $d\le k$
then $T$ has codimension at most one in $U$. Fiber sizes are constant
on each $T$-coset. Every coset is occupied since the image of $X$
contains zero and generates $U$. If there are two cosets their sizes
per fiber cannot be one and two, because $3|T|$ is not a power of two.
If every fiber has size two, its elements differ by $\sum_i e_i$,
giving a period. Thus all fibers have size one.

Write $X$ as the graph of $f:U\to R$. For each $j$ the bit $f_j$
has constant differences along every $\bar v_i$ with $i\ne j$, by
(1). These $k-1$ directions are independent. The set of directions
with constant differences is a subspace and the constants are linear
on it. Since $d\le k$, subtracting a linear extension leaves a function
of at most one bit, hence an affine function. Thus every $f_j$ is
affine. The graph through zero is then a proper linear subspace,
contrary to generation. This proves $l\ge2k+1$ in all cases.

## Examples attaining the bound

Fix $k\ge2$ with indices cyclic modulo $k$. In dimension $2k+1$ use
coordinates $(t,x,y)$ with $t$ a bit and $x,y\in\mathbf F_2^k$.
Write $a_i$ for the $i$th $x$-axis vector and $b_i$ for the $i$th
$y$-axis vector. Take
$$
 A=\{(t,x,tx)\},\qquad
 B_i=\langle b_j:j\ne i\rangle+\langle a_{i+1}+b_i\rangle .
$$
The tile contains zero and spans, by first using $t=0$ and then
$t=1$. It is aperiodic since the difference of $tx$ along $(r,z)$
is $rx+tz+rz$, constant only for $r=0,z=0$. Each $B_i$ has dimension
$k$. A difference of tile points in $B_i$ with unchanged base is zero.
If the base changes by $a_{i+1}$, the $i$th output bit is unchanged
whereas the code requires it to change. Thus $A$ tiles with every
$B_i$ by the sizes. Their intersection is zero by first projecting
onto the base and then onto each output bit. The full list is stuck
at zero.

Omit $B_j$. Now $b_j$ is a common period, and after removing it
$a_j$ is a tile period. Removing both makes $b_{j-1}$ a common
period, since the exceptional generator for $B_{j-1}$ has become
$b_{j-1}$. Continue backwards around the cycle. After the last
output is removed, the tile fills the remaining quotient. This gives
compatibility after any omission.

For dimension $2k+2$ take the product of $A$ with a full extra bit
and append zero to every code. The extra bit is an initial tile
period. Its span is a proper common fixed point for the entire list,
and removing it first still works for each proper sublist.
