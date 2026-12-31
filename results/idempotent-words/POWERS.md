# All powers from one list of generators

Keep the notation of the [parity test](PROOF.md). The entire rank
and circle sequences can be read from the strand count, a
polynomial matrix and the equality classes of the subscripts.
All computations below are over $\mathbb F_2$. Let $E$ have one
column per distinct subscript in the word, with a one at each
occurrence of that subscript and zero elsewhere. Set
$$
                       M(t)=A+tA^{\mathsf T}.
$$

We need two finite lists.

1. Compute the Smith form of $M(t)$ over $\mathbb F_2[t]$. From its
   **nonzero** diagonal entries record the **positive** orders of
   vanishing at zero, with multiplicities. Call this list $P$.
2. Inside the polynomial kernel use the submodule
   $$
    K=\{z(t): M(t)z(t)=0,\quad E^{\mathsf T}z(1)=0\}.
   $$
   Take a polynomial basis of $K$ whose leading coefficient
   vectors are linearly independent over the field. Record the
   degrees of these basis vectors, **including zeros**, in a list $Q$.

The evaluation condition in step 2 is essential. For the single
letter $U_1$, $M=0$ but the module to use is $(t+1)\mathbb F_2[t]$.
This gives $Q=(1)$, and the first circle appears on squaring.

## Formulas

For each $k\ge0$ we have
$$
 \begin{aligned}
 c_k &=\sum_{q\in Q}\max(0,k-q),\\
 b_k=\frac{n-r_k}{2}
     &=\sum_{p\in P}\min(k,p)+\sum_{q\in Q}\min(k,q).
 \end{aligned}                                                    \tag{5}
$$
As before, $c_k$ counts circles made by the letters. Add $ka$ for
the exponent including the external scalar. The lists are multisets
throughout.

In particular, after erasing circles the least positive $k$ with
$v^k=v^{k+1}$ is
$$
                       \max(\{1\}\cup P\cup Q).                 \tag{6}
$$
The Jones word is idempotent exactly when both lists have all
entries at most one. The free-scalar test requires in addition
$a=0$ and $Q$ empty.

## Polynomial bases

Here are details ensuring that step 2 uses only the original word.
Write $\nu$ for the nullity of $M$ over the rational function field.
Smith reduction gives a polynomial basis of $\ker M$ from the
columns of the right change of basis corresponding to the zero
diagonal entries. The kernel has rank $\nu$. Since
$$
                   (1+t)\ker M\subseteq K\subseteq\ker M,
$$
$K$ has this same rank. More explicitly, make an invertible
**constant** change among the kernel basis vectors so that the
nonzero $E^{\mathsf T}z(1)$ in the new basis are independent.
This is just elimination of the matrix of these images by column
operations.
Multiply each vector with nonzero image by $1+t$, leaving the
others alone. The resulting vectors form a basis of $K$, since
the condition is exactly that the polynomial coefficients of
those particular vectors before multiplication vanish at $1$.

If the leading vectors of a basis are dependent, take a dependence
and choose a participating column of largest degree $h$. Add to it
each other participating column of degree $g$ multiplied by
$t^{h-g}$. This is an invertible column operation. The chosen
column stays nonzero and its degree decreases. The sum of degrees
therefore proves termination. With independent leading vectors, a
nonzero combination of basis columns with coefficients $f_i$ has
degree
$$
                    \max_{i:f_i\ne0}(\deg f_i+q_i),
$$
because the terms at that degree cannot cancel. Hence the dimension
over $\mathbb F_2$ of the vectors in $K$ of degree less than $k$,
including the zero vector, is
$$
                         \sum_i\max(0,k-q_i).                    \tag{7}
$$
This also proves independence of the list of degrees from the
choices. The difference of (7) at $k+1$ and $k$ counts the $q_i$
at most $k$.

## Truncated solutions

For $k\ge1$, put $z(t)=\sum_{j=0}^{k-1}z_jt^j$, where $z_j$
is the column of increments in copy $j+1$. With top zero, (3)
shows that the coloring equations are
$$
 Az_0=0,\qquad Az_j=A^{\mathsf T}z_{j-1}\quad(1\le j<k).
$$
These equations say precisely that $M(t)z(t)=0\bmod t^k$.
Both invertible Smith multipliers remain invertible modulo $t^k$.
A zero diagonal entry contributes $k$ dimensions to the kernel,
and an entry of order $p$ contributes $\min(k,p)$, since the factor
of order zero acts invertibly. By (2),
$$
                    c_k+b_k=k\nu+\sum_{p\in P}\min(k,p).        \tag{8}
$$

To count just the circles, impose bottom zero as well. Each boundary
path then has prescribed color, leaving a space of dimension $c_k$.
By summing the updates in (3), the final bottom vector is
$y=R^{\mathsf T}z(1)$. The vectors $e_i+e_{i+1}$ for distinct
subscripts are independent: the least subscript of a nonempty sum
has a one in its own slot. Thus $y=0$ is equivalent to
$E^{\mathsf T}z(1)=0$.

Crucially, when $y=0$, the remaining coefficient of $M(t)z(t)$,
that of $t^k$, vanishes too. It is
$A^{\mathsf T}z_{k-1}=Ry$. The solutions with both boundaries zero
are consequently exactly the vectors of $K$ of degree less than $k$.
Equation (7) proves the first formula in (5). Subtract it from (8)
and use $|Q|=\nu$ to obtain the second. The case $k=0$ follows
directly.

## Stabilization and recovery

For $k\ge0$,
$$
 b_{k+1}-b_k=\#\{p\in P:p>k\}+\#\{q\in Q:q>k\},
 \qquad c_{k+1}-c_k=\#\{q\in Q:q\le k\}.                        \tag{9}
$$
If $r_{k+1}=r_k$, then $v^{k+1}=v^k v$ retains every upper pair
of $v^k$ and $v^{k+1}=v v^k$ retains every lower pair of $v^k$.
There is no room for additional pairs. Again the through strings
are uniquely determined by planarity. This proves (6) and the
Jones test. When $P,Q$ have entries at most one, the additional
scalar increase from the first to the second power is $a+|Q|$,
proving the free test.

Conversely the two sequences determine both lists. The second
difference of $c_k$ at $k\ge1$ counts copies of $k$ in $Q$, and
$c_1$ counts its zeros. Subtraction in (9) then determines $P$,
which has only positive entries.

For example, for $v=U_1U_2U_3$ on four strands the pencil has rows
$(0,t,0),(1,0,t),(0,1,0)$. It has rank two and a unit minor of
size two. Its polynomial kernel is generated by $(t,0,1)^{\mathsf T}$,
whose value at one does not satisfy the boundary condition. Thus
$P$ is empty and $Q=(2)$. The ranks start $4,2,0,0,\ldots$ and
the circle counts start $0,0,0,1,\ldots$.

This example also explains why the polynomial matrix alone does
not suffice for the Jones test. On the same four strands replace
the last letter by $U_1$. The pencil is unchanged, but now the
first and last positions are in the same equality class. The
generator of the kernel already satisfies the boundary condition,
so $Q=(1)$. This agrees with $U_1U_2U_1=U_1$.
