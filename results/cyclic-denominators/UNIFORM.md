# One word suffices for every nonzero right side

[Question](README.md) · [Finite recurrence](PROOF.md) · [Coverage criterion](CONTINUOUS.md) · [Word identities](WORD.md) · [Exact denominator](CLOSED.md) · [Checks](uniform.py)

**Theorem.** Let $N\ge 8$, $q\ge 320N$ and $1\le F<q$ be integers. There is an explicitly specified continuous piecewise linear extreme function for the one-row infinite group problem with right side $F/q$, breakpoints on the $1/q$ grid and arithmetic complexity at least $2^{N-1}$. In particular
$$
 d_{\rm ext}(q,F)\ge 2^{\lfloor q/320\rfloor-1}\qquad(q\ge2560)
$$
uniformly, including $F=1$. The grid vector itself is a finite vertex. The argument here is a written proof.

The six-entry word from the finite construction can be used at consecutive sites, after changing its linear terms. Its downward step is covered by an *upper* additive triangle. Two successive minimum convolutions fill the adjacent intervals. A final linear tilt makes one more inequality tight and determines the function uniquely.

## The word

Let $L=6N$, $c=(2,3,4,5,6,3)$ and, for $0\le i=6n+r\le L$ with $0\le r<6$, put
$$
 a_i=2^n c_r-2-i+4\lfloor(i+1)/6\rfloor,\qquad
 b_j=\min_{u+v=j}(a_u+a_v),\qquad
 d_k=\min_{i+j=k}(a_i+b_j).
$$
The indices of $b,d$ range from zero to $2L,3L$, respectively. All minima use in-range indices. Use linear interpolation between consecutive entries. Set $g=2^{N-1}-1$ and $A=a_L=2^{N+1}-2-2N$, so $3g\le A\le4g$. The first seven entries of $a$ vanish. The six successive steps in block $n$ are
$$
 (2^n-1)(1,1,1,1,-3,1).
$$
In particular $0\le a_i\le6g$. The steps of all three words lie in $[-3g,g]$. For a convolution, increase a nonterminal index of a minimizing tuple to bound the next value from above, and decrease a positive index of a minimizing tuple at the next value for the reverse bound.

We need the following facts about the word. The [hand calculation](WORD.md) proves them. An independent finite table check follows.

1. In each block $n<N$, write pairs as offsets from $6n$. For $i=0,1,2,3$ the pairs $(i,5),(i+1,5),(i,6)$ minimize the two-term sums for their respective totals. So do $(4,5),(5,4),(5,5)$ and $(5,5),(5,6),(6,5)$. In addition, $(0,1),(-4,5)$ are minimizing for $1\le n<N$, and $(-2,11)$ is minimizing for $1\le n\le N-2$.
2. At each step of $b$ or $d$ there is a minimizing pair or triple which remains minimizing when its first index increases by one. Equivalently the other indices can be held fixed for the whole step.
3. For $0\le i\le j\le L$ one has $b_i\le a_j$. Consequently $d_i\le b_j$ for $0\le i\le j\le2L$. Indeed write $b_j=a_r+a_s$. For $i\le r$ use $d_i\le b_i\le a_r$. Otherwise use $d_i\le a_r+b_{i-r}\le a_r+a_s$.

### Optional finite check

For a sum of $h=2$ or $3$ indices with total $6hn+t$, $0\le t\le6h$, $0\le n<N$, subtract $6n$ from each index to get offsets $e_1,\ldots,e_h$. Up to terms common to the row the cost is
$$
  2^n W+4J,\qquad W=\sum_j 2^{\lfloor e_j/6\rfloor}c_{e_j\bmod6},
  \quad J=\sum_j\lfloor(e_j+1)/6\rfloor.
$$
It suffices to check offsets in $[-23(h-1),23]$. Indeed $(t-4h)/6\le J\le(t+h)/6$. Taking offsets in $[0,6]$ gives $W\le18$, while one offset at least 24 gives $W\ge32$. The saving in $4J$ is at most $10$. With all offsets at most 23, the lower limit follows from their sum.

For $n=0$ keep nonnegative offsets and minimize $W+4J$. For $n\ge1$ allow all the listed offsets and keep tuples minimizing *both* $W$ and $2W+4J$. Such a tuple minimizes at every $2^n\ge2$. Finally discard witnesses outside $[-6,6]$, so every retained tuple is in range even at the two end blocks. The pairs in item 1 pass this test, with $(-2,11)$ checked separately by comparison to $(4,5)$, whose $W,J$ are identical. For item 2 the following first coordinates work at the successive steps, using the unchanged remaining coordinates from a minimizing tuple. The [checker](uniform.py) tests each listed first coordinate with the required remaining coordinates.


|Size|Block|First offsets in order of increasing $t$|
|---|---|---|
|2|0|0, 0, 0, 0, 0, 0, 0, 1, 2, 3, 4, 5|
|2|positive|0, −4, −3, −2, −1, 0, 0, 1, 2, 4, 5, 5|
|3|0|0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 2, 3, 4, 5|
|3|positive|0, −4, −2, −1, −1, 0, −4, −3, −2, −1, 0, 0, 0, 1, 4, 5, 5, 5|

For item 3 compare $a_j$ to the largest $b_i$ through $j$ directly for $0\le j<36$. For $6n\le j<6n+6$ and $n\ge6$ split $i\le j$ as evenly as possible. Both halves have block index at most $n-3$. Thus
$$
 b_i\le12\cdot 2^{n-3}\le 2\cdot2^n-2n-6\le a_j.
$$

## Geometry and heights

Work modulo $q$, first choosing the sign of the coordinate so that the target residue is $H=q-F$ with $1\le F\le q/2$. Here $F$ denotes the smaller distance of the original residue from zero. Let
$$
 K\in\{32,33,34\},\quad K\equiv H\pmod3,\qquad
 D=K+3L,\quad p=(H-D)/3,\quad m=p+L,\quad \ell=3A+Kg.
$$
We have $H=3m+K=3p+D$ and $p\ge2D$ since $H\ge160N\ge7D$. Also $\ell>42g$ since $A=4g+2-2N$ and $N\ge8$.

On the integer grid from $0$ to $2p$ prescribe the following function $V$ and interpolate linearly. The entries at shared endpoints agree.

|Argument|Range|Height|
|---|---|---|
|$t$|$0\le t\le K$|$gt$|
|$D-k$|$0\le k\le3L$|$\ell-d_k$|
|$t$|$D\le t\le p$|$\ell$|
|$p+i$|$0\le i\le L$|$\ell+a_i$|
|$m+t$|$0\le t\le K$|$\ell+A+gt$|
|$H-2p-j$|$0\le j\le2L$|$2\ell-b_j$|
|$t$|$p+D\le t\le2p$|$2\ell$|

Complete $[0,H]$ by $V(H-t)=4\ell-V(t)$. The overlap is exactly the final flat interval. The slopes on $[0,H]$ belong to $[-3g,g]$. In the two reversed lists the minus sign on the height cancels the reversal of the argument.

### Triples with sum $H$

We claim that
$$
 V(t)+V(x)+V(y)\ge4\ell\qquad (t+x+y=H,\quad 0\le t\le x\le y).
$$
It suffices to check integral triples. The unit grid divides the plane of the sum into triangles with integer corners on each of which the slack is affine. Equivalently we need $V(t)+V(x)\ge V(t+x)$.

If $t\le K$ use the upper slope bound. Suppose next that $t=D-z\in[K,D]$.

* For $x\le D$, we have $t+x\le2D\le p$. The left side is at least $2(\ell-18g)>\ell$, enough.
* For $x\ge m+K$, both $V(x),V(y)$ are at least $2\ell-12g$. Indeed the output word has this lower bound, and after the middle interval the values are at least $2\ell$. Adding $V(t)\ge\ell-18g$ suffices since $\ell>42g$.
* On $[m,m+K]$, $V(x+t)-V(x)$ is nonincreasing by the upper slope bound. Thus it remains to treat $D\le x=p+i\le m$, allowing $i<0$. Put $a_i=0$ for negative $i$ in this argument. If $x+t\le m$ then $V(x+t)\le\ell+6g$, whereas $V(x)+V(t)\ge2\ell-18g$.
* Otherwise put $j=z-i$, so $x+t=H-2p-j$. If $j<0$, then $x+t\le m+D\le2p$ is on the middle flat. Here $d_z\le a_i$ by item 3 and $d_z\le b_z$ for $z\le L$. If $0\le j\le2L$, we need $d_z\le a_i+b_j$. For $i\ge0$ this is the definition. For $i<0$ use $z<j$ and item 3.
* If $j>2L$, we are on the rising join. We need
  $$d_z\le a_i+2A+g(j-2L).$$
  For $z\le2L$ use item 3 with $b_{2L}=2A$. Otherwise split $z=(z-2L)+L+L$ and use $a_{z-2L}\le a_i+g(j-2L)$. The extension by zero still has upper slope $g$.

Finally suppose $t\ge D$. If $y\ge p+D$, one term is at least $2\ell$ and both others are at least $\ell$. If $y\le m+K$, each argument $u$ has $V(u)\ge\ell+A+g(u-m)$ by the upper slope bound and the join. These three lower bounds sum to $4\ell$.

The remaining case is $y=H-2p-j$ for $0\le j\le2L$, so $t+x=2p+j\le2m$. If $x\ge m+K$, then $V(x),V(y)\ge2\ell-12g$ and $V(t)\ge\ell$, which already suffice. For $m<x<m+K$ move $x-m$ units from $x$ to $t$. The new pair has both coordinates at most $m$. The sum of their heights cannot increase, since the height at $x$ drops at rate $g$. Write the adjusted pair as $p+r,p+s$, with $r+s=j$. If both offsets are nonnegative, $a_r+a_s\ge b_j$ by definition. Otherwise the positive offset is at least $j$ and its entry is at least $b_j$ by item 3. This proves the claim.


## A tilt fixing the other arc

Define a rational number $\mu$ and a positive normalizing factor $T$ by
$$
 q\mu=\max\left\{3gF-4\ell,\quad
  \max_{i+j+k=H-F}\big(V(i)+V(j)+V(k)-8\ell\big)\right\},
 \qquad T=4\ell+\mu H.
$$
The inner maximum runs over nonnegative integers. Equivalently, [the closed formula](CLOSED.md) is $q\mu=\max\{-3\ell,3gF-4\ell\}$, so the construction needs no maximization over triples. In particular
$$
 T\ \ge\ F(4\ell+3gH)/q\ \ge\ 3g/2\ \ge\ 2^{N-1}.
$$
Define $U(t)=V(t)+\mu t$ on $[0,H]$ and $U(t)=-Tt/F$ on $[-F,0]$, with period $q$. These prescriptions agree at the joins and give $U(H-t)=T-U(t)$.

For three arguments with sum congruent to $H$ we require their heights to sum to at least $T$. If all belong to $[0,H]$ their ordinary sum is either $H$ or $H+q$. The first case is proved above. In the second, reflecting each argument about $H/2$ gives sum $H-F$, so the inner maximum gives exactly the required inequality, again by checking integral corners. If one argument is $-u\in[-F,0]$ use
$$
 U(x-u)-U(x)\le Tu/F=U(-u).
$$
Indeed every slope on the circle is at least $-T/F$ by $q\mu\ge3gF-4\ell$. This proves subadditivity on the circle. It also implies nonnegativity, since a negative value would give arbitrarily negative upper bounds on its multiples, contradicting boundedness. By symmetry $U\le T$. Thus $U/T$ is minimal by the Gomory–Johnson characterization.

## Why each interval is covered

In an additive triangle all nondegenerate projections are covered, and along an additive edge with a fixed coordinate coverage transfers between the other projections. These are the interval-lemma consequences in the [coverage argument](CONTINUOUS.md). We apply them to $U$. The common linear term on $[0,H]$ leaves all equalities of sum $H$ and all ordinary additive equalities on this interval unchanged.

* Each origin ramp is covered by its own triangle. The join has slope $g+\mu$, hence is covered by addition of small positive arguments on the first ramp.
* In $x,y\in[D,p]$ with $x+y\ge p+D$ one has $U(x)+U(y)=U(x+y)$. The projections of this triangle cover the whole low flat and the middle flat of $V$.
* Take two input arguments $p+i,p+j$ and their complement $H-2p-i-j$. The triples in item 1 give additive lower triangles in the block squares at offsets $(0,5),(1,5),(2,5),(3,5),(5,5)$. For the downward step use the upper triangle at $(4,4)$ with corners $(4,5),(5,4),(5,5)$. This covers all input intervals. Item 2 for pairs transfers coverage to every output interval.
* For item 2 with triples write the indices as $i,r,s$ and put $j=r+s$. Then $d_k=a_i+b_j$ and $d_{k+1}=a_{i+1}+b_j$ with $k=i+j$. Thus
  $$U(D-k)+U(p+i)=U(H-2p-j)$$
  also holds with $k,i$ both increased by one. The fixed sum on the right transfers coverage to the step of the third word.

Reflection covers everything else.

## Uniqueness and denominator

We prove that the tight equalities already fix the normalized grid vector. Let $W$ be any finite minimal function of unit height sharing them. A midpoint decomposition of $U/T$ preserves all such equalities, so uniqueness suffices.

The flat triangle makes $W(t)=\alpha+\beta t$ on $[D,p]$ and $W(t)=2\alpha+\beta t$ on $[D+p,2p]$ at the integers. Indeed compare $(t,p)$ with $(t+1,p-1)$ for $D\le t<p$. Reflection gives $4\alpha+\beta H=1$. In addition $W(p+i)=\alpha+\beta(p+i)$ for $0\le i\le6$ by adding $D$, since $a_0,\ldots,a_6$ vanish and $p-D\ge6$.

Put $z_i=W(p+i)-\alpha-\beta(p+i)$. The minimizing pairs from item 1 with equal total retain equal sums of $z$. Write $A_n=z_{6n}$ and $x_n=z_{6n+1}-A_n$. The ties at offsets 6 through 9 give
$$
 z_{6n+r}=A_n+r x_n\ (0\le r\le4),\qquad z_{6n+5}=A_{n+1}-x_n
 \qquad(0\le n<N).
$$
The offset 1 ties show that $A_{n+1}-A_n-2x_n$ is constant, necessarily zero since $A_0=A_1=x_0=0$. The other offset 9 tie is
$$
 A_n+3x_n+A_{n+1}=A_{n-1}+4x_{n-1}+A_{n+2}-x_{n+1}
 \qquad(1\le n\le N-2).
$$
Hence $x_{n+1}-x_n=2(x_n-x_{n-1})$, just as in the [finite recurrence](PROOF.md). With $\lambda=x_1$ this gives $x_n=\lambda(2^n-1)$ and $z_i=\lambda a_i$ throughout.

The last input step has slope $g+\mu$ in $U$. Adding 1 there gives $W(1)=\beta+\lambda g$. The positive ramp and the join have this same unit increment in $W$. In particular
$$
 1=2W(m)+W(m+K)=3W(m)+KW(1)
 =3\alpha+\beta H+\lambda(3A+Kg),
$$
so $\alpha=\lambda\ell$. Every output entry is determined by a minimizing pair, and every entry of the third word is determined by the fixed-sum equality used for its coverage. Together with reflection and the ramps this yields
$$
 W(t)=\lambda V(t)+\beta t\quad(0\le t\le H),\qquad
 W(-u)=u/F\quad(0\le u\le F).
$$

If the first term determines $q\mu$, the input step from $L-2$ to $L-1$ has slope $-T/F$ in $U$. Adding $-1$ from its right endpoint gives $\beta-3\lambda g=-1/F$, hence $q\beta=\lambda(3gF-4\ell)$. If the second term wins, use the tight triple of sum $H+q$ reflected from a maximizing triple $i,j,k$. Its equality gives $q\beta=\lambda(V(i)+V(j)+V(k)-8\ell)$. Either way $\beta=\lambda\mu$. Hence $1=4\alpha+\beta H=\lambda T$, proving uniqueness.

The difference of the two grid increments at $p+6$ and $p$ is exactly $1/T$. If $B$ is a common denominator then $B/T$ is a positive integer, so $B\ge T$. The vertex and complete coverage prove continuous extremality by [Köppe and Zhou, Theorem 3.2](https://arxiv.org/pdf/1506.00017v3#page=24), which draws this implication from [Basu, Hildebrand and Köppe, Corollary 3.4](https://arxiv.org/pdf/1206.2079#page=20). Equivalently, each summand in a midpoint decomposition is minimal, continuous at zero by domination, then continuous everywhere by subadditivity. The tight triangles and edges force affinity between grid points. Uniqueness on the grid now gives equality everywhere. Undo the initial choice of sign and scale positions by $1/q$.

The [exact arithmetic](CLOSED.md) also gives the full set of slopes. In particular the two ends of a downward step in a positive-index block are consecutive grid points at which the slope changes. Thus no smaller grid denominator can contain every breakpoint.

Run `python3 -IB uniform.py` in this directory for the certificate and exact sample checks. The sample checks enumerate all grid pairs and trace coverage independently of the indicated triangles. The proof above supplies the quantifiers and uniqueness.
