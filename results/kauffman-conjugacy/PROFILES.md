# All joint profiles of ranks and stored circles

Let $x=c^mD\in K_n$ and use the ranks $r_j$ and exponents $e_j$
of [the classification](PROOF.md). The rank sequence alone was
characterized and realized in planar form by [paper 158, Theorem
4.3](https://rstation.ai/problems/math/papers/158). Here we prescribe
the two sequences simultaneously.

## Theorem

Define for $j\ge0$ the half-drop $h_j=(r_j-r_{j+1})/2$ and for
$j\ge1$ put
$$
              a_j=h_{j-1}-h_j,\qquad
              b_j=e_{j+1}-2e_j+e_{j-1}.
$$
The complete parameters are the two nonnegative integers $m,s$ and
two finitely supported arrays of nonnegative integers satisfying
$$
                  n=s+2\sum_{j\ge1}j a_j,\qquad b_j\le a_j.
                                                               \tag{1}
$$
There is one endpoint condition. If $n>s=0$, then $b_J>0$ for
$J=\max\{j:a_j>0\}$. The inverse formulas are
$$
 r_k=s+2\sum_{j\ge1}(j-k)_+a_j,\qquad
 e_k=km+\sum_{j\ge1}(k-j)_+b_j,\qquad
 t=m+\sum_{j\ge1} b_j.
                                                               \tag{2}
$$
In particular the first $\lfloor n/2\rfloor+1$ positive powers
suffice for the representation test, including its last increment.

## Necessity

A full-rank element is a scalar times the identity. Otherwise split
$x=c^muv$ at rank $r<n$ and write $vu=c^bF$, with $F$ circle-free
of rank $q$. The middle row in this last product has $n$ vertices.
It takes at least one per through string of $F$, at least two per
top hook and per bottom hook of $F$, and at least two per circle.
This is because each exposed endpoint of $F$ enters that row
through a separate string on its side. Hence
$$
                     n\ge 2r-q+2b.
$$
The power reduction gives $r_1=r$, $r_2=q$, $e_1=m$,
$e_2=2m+b$. Consequently $a_1=(n-2r+q)/2\ge b=b_1\ge0$.
If $r=0$ the nonempty middle row has only circles, so $b>0$.
The reduction to $c^{m+b}F$ shifts the arrays by one. Induction
gives all the inequalities and the endpoint condition. Summing
the successive differences now proves (1) and (2).

## Sufficiency

Assume the data satisfy the theorem and define the intended ranks
by (2). For an empty pair of arrays use $c^m1_n$. Otherwise take
$r=r_1<n$, $q=r_2$. On degree $r$ the shifted arrays, the same
$s$ and initial exponent $m+b_1$ meet the conditions. If $r=0$
the smaller problem has empty arrays. By induction obtain a
matching $F$ of rank $q$ with the required smaller profile after
multiplying it by $c^{m+b_1}$.

We construct full possible rank halves $v:r\to n$, $u:n\to r$
with $vu=c^{b_1}F$.

1. Give each through string of $F$ one middle position. For each
   top hook use two middle positions reached from the top by
   through strings of $v$ and joined by a hook of $u$. Reverse
   this for each bottom hook.
2. The through strings are ordered. In each gap, including the
   two exterior gaps, place the top hook endpoints in their old
   order and then the bottom hook endpoints in their old order.
   This preserves planarity, since the hook intervals on either
   side avoid through endpoints of that side. Put $b_1$ pairs of
   consecutive positions at one end and join each pair on both
   sides to make the required circles.
3. This used $2r-q+2b_1$ positions. There are $2(a_1-b_1)$ left.
   Replace any one existing position by three consecutive ones.
   Keep its old $v$ edge at the first and its old $u$ edge at
   the last. Join the last two in $v$ and the first two in $u$.
   This is a subdivision by two short hooks, preserving both
   planarity and the product. Repeat until the size is $n$.

A position for the last operation exists even if there are no
through strings of $F$. The only obstruction would be $r=b_1=0$,
which would make $s=0$ and $J=1$, contrary to $b_J>0$.
The reverse product $uv$ has no newly formed circle, since all
$r$ intervening points are traversed. Now $x=c^muv$ has the
requested profile by the reduction. $\square$

## Counting the classes

At fixed starting exponent $m$ count representation classes by
degree $n$ and drift excess $t-m$. Write
$$
                 B_j=\frac{1}{(1-z^{2j})(1-yz^{2j})}.
$$
The number is the coefficient of $z^ny^{t-m}$ in
$$
 1+\frac{z}{1-z}\prod_{j\ge1}B_j+
                   \sum_{J\ge1}y z^{2J}\prod_{j=1}^J B_j .      \tag{3}
$$
Indeed the two independent multiplicities are $a_j-b_j$ and $b_j$.
The middle term sums over positive $s$, and the final term marks
one required copy of the last positive $b_J$ when $s=0<n$.
The leading one is degree zero.

For the primary closure or shift, hold $m$ fixed and choose
$s=0,\ldots,n$ of the parity of $n$. The possible values of $t-m$
are the integers from zero to $(n-s)/2$, omitting zero only when
$s=0<n$. All occur by taking just $a_1=(n-s)/2$ and choosing $b_1$.
For $d=\lfloor n/2\rfloor$ this gives
$$
       \frac{(d+1)(d+2)}{2}-\mathbf1_{\{n>0,\ n\text{ even}\}}
$$
classes **meeting** that exponent slice. Left, Otto and zero-avoiding
conjugacy give $d+1$ such classes. Unit conjugacy gives the Catalan
number $C_n$. The [natural count](NATURAL.md) uses primitive diagrams.

Without a bound on $m$, each equivalence relation in the table has
countably many classes, already distinguished by the scalar powers.
One-step primary conjugacy need not be transitive, so its answer is
a test and a witness count rather than an equivalence-class count.
