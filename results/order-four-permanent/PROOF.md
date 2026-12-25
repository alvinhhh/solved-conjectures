# The maximum permanent at order four

[Statement and sources](README.md) · [Lean theorem](../../lean/FourAnswer.lean) · [Stability](../../lean/FourStability.lean) · [Finite checks](verify.py)

**Priority correction, 25 December 2026 UTC.** [Blake Stone](https://github.com/blakestone-x/math/blob/8573891beee06893aec9725bae682663aeadb46c/Combinatorics/Taranenko-Order4-Polystochastic-Even-Maximum-20261224/paper.tex) proved the maximum for arbitrary arrays in even dimensions and binary arrays in all dimensions. The argument below settles the remaining odd-dimensional case with unrestricted entries. See the [comparison and formal scope](README.md#questions-and-prior-work).

Let $I$ have four symbols and let $d\ge2$. A polystochastic array $A$ on $I^d$ has nonnegative real entries summing to one on each line, where one coordinate varies and all others are fixed. Write $x\perp y$ when $x$ and $y$ differ in every coordinate. A diagonal is an unordered set of four pairwise such points.

**Theorem.** The maximum is
$$
\max_A \operatorname{per} A
=\max_A\sum_{D\text{ diagonal}}\prod_{x\in D} A_x
=F_d:=\frac{8^d(3^d+6+9(-1)^d)}{1536}.
$$
The indicator of $\sum_i x_i=0$ in the Klein four group attains it. Every maximizing array has entries in $\{0,1\}$.

Sections 1–4 prove this result and a bound on the deficit. Section 5 classifies all equality cases. Section 6 applies the result to Latin hypercubes.

## 1. Complementary products

Choose a two-element set $C_i\subset I$ in each coordinate. Put $C=\prod_i C_i$ and $C'=\prod_i(I\setminus C_i)$. Define
$$
S(C)=\sum_{\substack{x,y\in C\\x\perp y}} A_x A_y
$$
using ordered pairs. In an ordered diagonal the first two points determine $C$ and the last two span $C'$. Conversely any such two pairs form an ordered diagonal. Thus
$$
24\operatorname{per} A=\sum_C S(C)S(C')\le\sum_C S(C)^2. \tag{1}
$$
The difference is $\tfrac12\sum_C (S(C)-S(C'))^2$ since the complement operation is an involution.

## 2. Rectangles and slices

In a term of $S(C)^2$, let $T$ be the set of coordinates where the first point of the second pair agrees with the first point of the first pair. In the remaining coordinates it agrees with the second point. Fix $T$, write $t=|T|$, and split the first pair as $(p,q),(p',q')$ on $T$ and its complement. Summing over $C$ gives the contribution
$$
W_T=\sum_{p\perp p',\,q\perp q'} A_{pq} A_{p'q'} A_{pq'} A_{p'q}.
$$
For the empty set of coordinates the empty word differs everywhere from itself. This convention includes $t=0,d$.

Replace $A_{pq}A_{p'q'}$ by the mean of their squares. The resulting two sums agree upon swapping the first two points. In particular,
$$
W_T\le\sum_{p\perp p',\,q\perp q'} A_{pq}^2 A_{pq'} A_{p'q}. \tag{2}
$$
The deficit is the sum of
$\tfrac12 A_{pq'}A_{p'q}(A_{pq}-A_{p'q'})^2$
over the same indices.

In a slice with $j$ free coordinates through $x$, the sum over points differing from $x$ in every free coordinate is
$$
s_j(A_x),\qquad s_j(a)=3^j/4+(-1)^j(a-1/4).
$$
Indeed, subtract $1/4$ from every entry. Summing over the three alternatives in one coordinate negates the current entry of this centered array by the zero line sum. Repeat in all $j$ coordinates and restore $3^j/4$. In particular $s_0(a)=a$.

For fixed $x=(p,q)$ the two remaining sums in (2) are independent. Thus
$$
W_T\le\sum_x A_x^2 s_t(A_x)s_{d-t}(A_x).
$$

## 3. The scalar inequality

Since $\sum_T W_T=\sum_C S(C)^2$, we have
$$
24\operatorname{per} A\le\sum_x A_x^2\Phi_d(A_x),\qquad
\Phi_d(a)=\sum_{t=0}^d\binom dt s_t(a)s_{d-t}(a).
$$
Expanding each product and applying the binomial theorem gives
$$
\Phi_d(a)=\frac{6^d}{16}+\frac{2^d}{2}(a-1/4)+(-2)^d(a-1/4)^2.
$$
For $0\le a\le1$ the difference $\Phi_d(1)-a\Phi_d(a)$ factors as
$$
(1-a)
\begin{cases}
\Phi_d(1)+2^d(a+a^2), & d\text{ even},\\
\Phi_d(1)-2^d a^2, & d\text{ odd}.
\end{cases}
$$
In even dimensions $\Phi_d(1)=2^d(3^d+15)/16$. In odd dimensions $d\ge3$ we have $\Phi_d(1)=2^d(3^d-3)/16>2^d$. The factor after $1-a$ is always positive. All entries lie in $[0,1]$ and $\sum_x A_x=4^{d-1}$ by the line sums. Consequently
$$
24\operatorname{per} A\le\Phi_d(1)\sum_x A_x=24 F_d.
$$

More precisely, write $c_d=\Phi_d(1)$ for even $d$ and $c_d=\Phi_d(1)-2^d$ for odd $d$. Keeping the factor $A_x(1-A_x)$ gives
$$
F_d-\operatorname{per} A
\ \ge\ \frac{c_d}{24}\sum_x A_x(1-A_x)
\ \ge\ \frac{2^d}{48}\sum_x A_x(1-A_x).
$$
In particular attaining $F_d$ requires a zero-one array.

## 4. Attainment

Identify the symbols with $V=(\mathbb Z/2)^2$. The array supported with weight one on $\sum_i x_i=0$ is polystochastic because each missing symbol is uniquely determined. Three supported corners of any rectangle force the fourth by subtracting the sum equations. Thus every deficit in (2) vanishes. The scalar inequality after multiplication by the entry is exact at zero and one.

For (1), let $h_i$ be the sum of the two symbols in $C_i$. This is nonzero and unchanged on taking the complement. If $\sum_i h_i\ne0$, neither product contains a pair of supported opposite points. Otherwise the linear map $J(a,b)=(b,a+b)$ sends each nonzero element of $V$ to a different nonzero element. Translation in coordinate $i$ by $Jh_i$ carries $C_i$ to its complement. All translations together preserve the coordinate sum since $\sum_i Jh_i=0$. Hence $S(C)=S(C')$, proving attainment.

## 5. Which arrays maximize?

Up to independent relabelling of symbols in each coordinate, all maximizers have the form
$$
A_x=\mathbf 1_{\{\sum_i x_i=0\text{ in }G\}},
$$
where $G=V$ in every dimension and $G=\mathbb Z/4$ is also possible in even dimensions. In dimension two the two descriptions coincide up to relabelling.

### Propagation along a fiber

Section 3 forces each entry of a maximizer to be zero or one. The support is therefore the graph of a Latin operation $f$ in $n=d-1$ variables. Choose symbols called zero in the inputs and rename the output so $f(0)=0$. Relabel each input separately by its bijection to the output on the line through zero. In the new labels

$$
f(0,\ldots,0,a,0,\ldots,0)=a
$$

in every position. The relabelling preserves the line sums and the permanent, so we still have a maximizer. For $n=1$ the conclusion follows at once. Assume $n\ge2$.

Fix an input position $i$. For a word $z$ on the remaining $m=n-1$ inputs let $\sigma_z(a)$ be the value of $f$ at $z$ with input $a$ at $i$. Each $\sigma_z$ is a permutation. We claim

$$
\sigma_z(0)=\sigma_w(0)\quad\Longrightarrow\quad\sigma_z=\sigma_w.
$$

Assume $\sigma_z(0)=\sigma_w(0)$ and first suppose $z\perp w$. Split the $d$ coordinates into the input $i$ together with the output, and the remaining $m$ inputs. Write $p=(0,\sigma_z(0))$ and $p'=(a,\sigma_z(a))$ for $a\ne0$. Then $p\perp p'$. Three corners $(p,z),(p,w),(p',z)$ are supported. Equality in (2) forces $(p',w)$ supported, because the deficit for that rectangle is

$$
\tfrac12 A_{p,w} A_{p',z}(A_{p,z}-A_{p',w})^2.
$$

This proves the claim for these two words.

For any fixed output $b$ the fiber $F_b=\{z:\sigma_z(0)=b\}$ has exactly one completion in each coordinate with the others fixed. It is connected by moves changing exactly two coordinates. Indeed one can set the first $m-1$ coordinates to their targets one at a time, recomputing the last after each change. Each nontrivial change also changes that last coordinate by uniqueness. For $m=1$ the fiber is a singleton, and for $m=2$ each such move already changes every coordinate.

For $m\ge3$, take two words in the fiber differing exactly at $r,s$. There is another word in the fiber differing everywhere from both. Reserve coordinate $r$ for completion and choose a third position $\ell\notin\{r,s\}$. In all positions except $r,\ell$ choose symbols avoiding the two original words. At $\ell$ the words agree, leaving three choices. Their three completions at $r$ are distinct by uniqueness of completion at $\ell$. At least one avoids both forbidden symbols at $r$. This proves connectivity by edges joining words that differ everywhere and establishes the claim on every fiber.

### Recovering the group law

Write $x^{(i)}$ for $x$ with input $i$ set to zero. The claim makes the following operation well-defined for all symbols $a,b$.

$$
a *_i b=\sigma_z(a)\quad\text{for any }z\text{ such that }\sigma_z(0)=b.
$$

Such $z$ exist by normalization. Thus $f(x)=x_i *_i f(x^{(i)})$. The operation has identity zero and is Latin in each argument, as is seen by using only inputs $i$ and one other input. Evaluating on inputs $i,j$ gives $a *_i b=b *_j a$ whenever $i\ne j$. For $n\ge3$ any two operations are opposite to a common third, so all coincide and the common operation is commutative. Evaluating three distinct inputs, first peeling off $a$ and then instead peeling off $c$, gives

$$
a*(b*c)=c*(a*b)=(a*b)*c.
$$

Hence this is an abelian group and $f$ is its iterated sum.

For $n=2$ the normalized Latin square is a loop of order four. If every nonidentity element squares to zero, two distinct nonzero elements multiply to the third, giving the Klein group. Otherwise let $a*a=b\ne0$ and denote the remaining symbol by $c$. Then $a*b=c$ and $a*c=0$ since $a*b=0$ would force $a*c=c$, already taken by $0*c$. Transposition gives the same products in the other order. The Latin property forces $b*c=c*b=a$, $b*b=0$ and $c*c=b$. This is addition modulo four with $a=1$. This enumeration also gives the two possibilities for the group when $n\ge3$. Negating the output converts the graph to the stated zero-sum form.

### The cyclic case

For odd $d$ a diagonal in the cyclic support would give total sum zero by rows but $d(0+1+2+3)=2$ modulo four by columns. Its permanent is therefore zero.

Let $d$ be even. In $\mathbb Z/4$ a pair of symbols is consecutive or antipodal. An odd number of consecutive coordinates prevents a supported opposite pair by parity, both for $C$ and $C'$. Otherwise the numbers of both kinds of coordinates are even. Translate each consecutive pair by $2$, half the antipodal pairs by $1$ and the rest by $-1$. This takes each pair to its complement and preserves the coordinate sum. Thus (1) is exact. As in Section 4 the rectangle and scalar bounds are exact.

The two classes differ in even dimension at least four. Fix all but three coordinates. In the Klein square any two rows exchange two entries on a suitable pair of columns. In the cyclic square rows differing by one cannot do so, as twice that difference is nonzero. This property survives independent relabellings.

## 6. Transversals

An $n$-dimensional Latin hypercube of order four gives a zero-one array in dimension $d=n+1$ by including the output as the last coordinate. Its transversals are exactly the diagonals in this support. The maximum number is therefore
$$
8^{n-2}\bigl(3^n+2+3(-1)^{n+1}\bigr).
$$
The iterated Klein group table attains it for all $n\ge1$, and the cyclic group table attains it for odd $n$. This recovers the maximality assertion already proved by Stone for [Taranenko, Conjecture 2](https://arxiv.org/pdf/1612.01797v3#page=6). The values on the two group tables are already given in Theorem 6 there.
