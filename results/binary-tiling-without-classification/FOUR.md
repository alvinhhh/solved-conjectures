# A three-dimensional space in a Walsh support with four large coefficients

Let $B$ have 32 points in an eight-dimensional binary vector space $V$.
Write $W_B(f)=\sum_{b\in B}(-1)^{f(b)}$ for $f\in V^*$. Suppose

* all nonconstant coefficients have magnitude $0,8$ or $16$,
* exactly four have magnitude $16$, and
* their four smaller sides on $B$ are pairwise disjoint.

A smaller side is the set of points taking the less frequent value
of the functional. Each has size eight. For instance, disjointness
follows if every affine section of codimension two has at most 16
points, since the intersection of the two larger sides would otherwise
have size $16$ plus the overlap.

**Theorem.** There is a three-dimensional linear subspace $D$ of $V^*$
on which $W_B$ never vanishes.

Consequently, any 32-element set $A\subset V^*$ whose nonzero differences
are zeros of $W_B$ tiles $V^*$ by $D$. Indeed, the translates $a+D$ are
disjoint and have total size 256. The theorem itself makes no assumption
about the existence of such an $A$. In the [four-section case](ORDER32.md#the-four-remaining-sections)
of the classification-free argument
for [Ferguson and Iosevich, Question 8.3](https://arxiv.org/pdf/2610.36417v1#page=17)
this avoids the need for a second set or a cubic normal form.

## Slicing

The four smaller sides partition $B$. Translate a point from side 0
to the origin. This changes only signs in the transform. The three
indicators of sides 1, 2 and 3 are restrictions of linear functionals,
independent by their values on the partition. In suitable coordinates
$V=E\oplus H$, with $\dim E=3$ and $\dim H=5$, we have
$$
 B=\bigcup_{i=0}^3\{a_i\}\times B_i,\qquad
 (a_0,a_1,a_2,a_3)=(0,e_1,e_2,e_3),\quad |B_i|=8.
$$
Let $u_i$ be the functional on $E$ whose values on the four labels
single out $a_i$. Thus $u_0=(1,1,1)$ and $u_1,u_2,u_3$ are the dual
basis. The four large coefficients occur at $(u_i,0)$.

Every affine Boolean function has weight on $B$ divisible by four,
since that weight is $(32\pm W_B(f))/2$. The supports of any two
such functions intersect in even size by the weight of their sum.
Taking one function to indicate side $i$ shows that every functional
on $H$ has even weight on $B_i$. In particular $c_i(y)=W_{B_i}(y)$
is divisible by four.

For $y\ne0$ in $H^*$ the sums $\sum_i(-1)^{x(a_i)}c_i(y)$ as $x$
varies have magnitude zero or eight. Up to global sign every pattern
of signs occurs. Maximizing therefore gives just three possibilities
for the list of magnitudes, up to permutation:
$$
 (0,0,0,0),\qquad(8,0,0,0),\qquad(4,4,0,0).
$$
Call the second type single and the third paired. Let $F$ be the set
of single and paired $y$, excluding zero, and write
$O_i=\{y:|c_i(y)|=4\}$ and $Y_i=F\setminus O_i$.

## Lifting a triangle

If $y,z,y+z$ all lie in $Y_k$, we can use $(u_k,0)$ as a third
generator along with lifts $(x,y)$ and $(w,z)$. At a single frequency
any lift works. At a paired frequency $s$ with pair $\{i,j\}$ a lift
$(p,s)$ works precisely when
$$
 (-1)^{p(a_i+a_j)}=\operatorname{sign}(c_i(s)c_j(s)).
$$
Adding $u_k$ preserves this test, since $k$ is outside the pair.
The at most three equations for $p=x,w,x+w$ are independent except
when all three are present and their pairs agree. Indeed, any dependency
would require the three vectors $a_i+a_j$ to be equal, and the six
pair sums are distinct and nonzero.

In that exceptional case the signs of $c_i(y),c_i(z),c_i(y+z)$
multiply to $+1$. Otherwise one could select an affine section by
$y,z$ in $B_i$ with count $(8-4-4-4)/4=-1$, using the two freely
chosen signs and their product. The same holds for $j$, proving
consistency. The three generators are independent by projection
onto $H^*$ and give the required $D$.

## A small sum-free bound

Every sum-free subset $Y$ of $\mathbb F_2^5$ of size at least 11
lies in a coset $v=1$ of a hyperplane. Here sum-free means
$Y\cap(Y+Y)=\varnothing$. Otherwise the system $v(y)=1$ is
inconsistent, giving an odd dependence. A shortest odd dependence
is a circuit, since any proper dependence or its complement in the
dependence would be shorter and odd. Its size is five by the dimension
bound and sum-freeness.

The five circuit points span a four-space. Its ten remaining nonzero
points are the distinct pair sums, all forbidden. In the other coset,
if occupied, translate the chosen points by one of them into that
four-space. The translated list contains zero and otherwise only
pair sums, since differences cannot be circuit points. The pairs
indexing these sums intersect pairwise, as two disjoint pairs sum
to the remaining circuit point. There are at most four such pairs
on five vertices, forming a star or a triangle or a subfamily of one.
This gives at most $5+1+4=10$ points in all.

## Counting the missing frequencies

Let $d_i$ be the affine dimension of $B_i$, so $3\le d_i\le5$.
The set where $|c_i|=8$ is the annihilator of the differences
of $B_i$. If $d_i=3$, its nonzero points are singles throughout
a punctured plane. Their zero-label lifts and $(u_0,0)$ suffice.

We may thus put $\delta_i=5-d_i\in\{0,1\}$ and $t=\sum_i\delta_i$.
There are $t$ singles, since every nonzero magnitude-eight occurrence
is single. Parseval gives $\sum_y c_i(y)^2=32\cdot8$, of which
$64(1+\delta_i)$ comes from magnitude eight. As each pair contributes
to exactly two $O_i$,
$$
 |O_i|=12-4\delta_i,\qquad |F|=24-t,\qquad |Y_i|=12-t+4\delta_i.
$$
Suppose all $Y_i$ are sum-free.

**Some $\delta_i=1$.** For each such $i$, the set $Y_i$ has size
$16-t\ge12$, hence lies in $v_i=1$ for a nonzero $v_i\in H$,
writing $v_i(y)=y(v_i)$. The unique nonzero annihilator $y_i$ of
the differences of $B_i$ is single, hence belongs to $Y_i$. Adding
$y_i$ preserves $O_i$ by a common sign change or no change. Exactly
four points of $O_i$ therefore lie in $v_i=1$. This leaves at most
12 places for $Y_i$, so $t=4$. Equality holds for all four indices.
Every point outside $F$ consequently lies in all four kernels.
There are 12 such points, forcing the four nonzero $v_i$ to coincide
since two independent kernels meet in only eight points. But
$F=\bigcup_iY_i$ has 20 points and cannot fit in one coset of size 16.

**All $\delta_i=0$.** Now $|Y_i|=12$ for all four indices. Again
choose $v_i=1$ on $Y_i$. The indicator $q_i$ of $O_i$ is a binary
quadratic polynomial of degree at most two. Indeed, it is the parity
of half the even weight of $y$ on $B_i$, equivalently the parity
of the number of pairs of points both taking value 1 under $y$.

On $v_i=1$ the polynomial is nonzero somewhere. Otherwise in coordinates
$(r,s)$ with $r=v_i$ it would equal $(1+r)\ell(s)$ for an affine
$\ell$ by separating terms containing $r$. Its total weight would be
zero, eight or sixteen, contrary to $|O_i|=12$. A nonzero quadratic
polynomial on four binary variables has weight at least four. For
a term of degree two, fix the other two variables arbitrarily, leaving
odd weight on each resulting square. Nonzero affine functions also
meet the bound. Thus exactly four points of $O_i$ occupy $v_i=1$,
as the other twelve places already belong to $Y_i$.

The eight points $L=H^*\setminus F$ lie in all four kernels.
The $v_i$ cannot all coincide since $F=\bigcup_iY_i$ has size 24.
Thus the common kernel equals $L$, a three-space. For fixed $i$ the
other coset of $L$ in $\ker v_i$ is entirely in $O_i$, since it
lies in $F$ and misses $Y_i$.

The polynomial $q_i$ vanishes on $L$, so its restriction to each
coset $a+L$ is affine in the variable in $L$, with linear part
$h\mapsto q_i(a+h)+q_i(a)+q_i(h)$. This part depends linearly on
the coset by polarization. It vanishes on both cosets in $\ker v_i$
and is therefore the same on the remaining two. If nonzero, these
two cosets contribute four points each. If zero, each contributes
zero or eight. Neither possibility gives the four still needed for
a total of twelve. This contradiction proves the theorem.

## Distinct complements and a full-dimensional example

In fact there are at least two choices of $D$ under these hypotheses.
In the triangle construction at most three independent linear
conditions are imposed on the six bits of $x,w$. This leaves at
least eight ordered lifts. A resulting space contains just two
lifts of $y$ and two of $z$, as its projection has one-dimensional
kernel. Thus each space accounts for only four ordered lifts.
The plane of singles in the case $d_i=3$ gives the same conclusion
with no conditions on $x,w$.

The case where all four slices span $H$ occurs. Use two copies of
each of the following subsets of $\mathbf F_2^5$, one per label:
$$
 C=\{(s,t,u,st,su)\},\qquad
 C'=\{(s,t,u,st+t+u,su+t)\},
 \qquad s,t,u\in\mathbf F_2.
$$
At a frequency $(a,b,c,d,e)$, summing over $t,u$ in $C$ gives
four times the sum of $(-1)^{as}$ over $s$ satisfying
$(b,c)=(ds,es)$. For $C'$ replace $(b,c)$ by $(b+d+e,c+d)$.
When $(d,e)$ is nonzero the compatibility test $eb+dc=0$ changes
by $d+e+de=1$, so exactly one sum has magnitude four and the other
vanishes. For $(d,e)=0$ both sums vanish away from the origin.
Thus both slices have full affine dimension. At each nonzero
frequency there are two fours or four zeros. At frequency zero
the four label contributions are all eight, giving the required
four large coefficients and disjoint smaller sides.

Run [the example check](check_four.py) with
`python3 -IB check_four.py`. For examples with all slice dimensions
three, four and five respectively, it finds 1,024, 256 and 128
distinct three-spaces by the triangle construction. These counts
refer to the exhibited lifts, without any claim of exhaustiveness
among all three-spaces.
