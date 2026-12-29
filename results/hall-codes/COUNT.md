# Two counts from the digits of a cyclic factor

[Results](README.md) · [Projection and dilation](PROOF.md) · [An application on 72 vertices](CHAINS.md)

For a step list $a:I\to G$ write $N$ for the number of subsets $B$ of
$G$ such that each $x\in G$ has exactly one $i$ with $x+a_i\in B$, and
$N_0$ for the number of these codes containing zero. These are counts
of distinct subsets, including translates when they are distinct. The
two formulas below allow the factor of order prime to the chosen prime
to be **any finite abelian group**.

For cyclic groups, see [Newman's criterion and the complementary
branching rule as recalled by Hu, Wang, Wang and Zhu, §§1–2](https://arxiv.org/pdf/2611.22849v1),
who credit Newman and Fan, Fan and Shi respectively. The independent
digit functions and first count in that case are due to
[Hu et al., Proposition 5.1 and Corollary 5.3](https://arxiv.org/pdf/2611.22849v1#page=6).
Interchanging the sets in their full branching case gives the second
criterion for cyclic groups. We count the permitted increments
directly below. For one digit with noncyclic complementary factor,
the fiber identity already appears in the proof of
[Szabó, Theorem 1, pp. 241–243](https://ac.inf.elte.hu/Vol_029_2008/doi/239_29.pdf#page=3).
The proofs below treat both orientations with arbitrary finite
abelian complementary factor.

## When the step list has prime-power size

Let $G=P\times Q$ with $P=\mathbb Z/p^a$, $p$ prime, $p\nmid|Q|$,
and $|I|=p^\ell$ with $0\le\ell\le a$. Write $a_t=(x_t,y_t)$.
Number the base-$p$ digits of $P$ from 0 up to $a-1$, starting with the
least significant. A prefix of length $i$ records the residue modulo $p^i$.

Call a position **active** if some two first components first differ
there. Let $R$ be the set of active positions and call the rest free.
For an active $i$ put

$$
 g_i=\#\{j<i:j\notin R\},\qquad
 L_i=\langle y_t-y_u:x_t\equiv x_u\bmod p^i\rangle\le Q.
$$

**Criterion and count.** A code exists if and only if $t\mapsto x_t$ is
injective and $|R|=\ell$. When the criterion holds,

$$
 E=\sum_{i\in R}p^{g_i}[Q:L_i],\qquad
 N=p^E,\qquad N_0=p^{E-\ell}.
$$

For each $y\in Q$ take exactly one point $(x,y)$ for every assignment
of the free digits of $x$. At each active $i$ use one arbitrary
digit-valued function of the following two inputs:

* the $g_i$ free digits below $i$,
* the coset $y+L_i$.

All choices are independent and every code arises uniquely this way.

### Proof of necessity

The [multiplier lemma](PROOF.md) and the Chinese remainder theorem allow
us to replace the steps simultaneously by $(k x_t,l y_t)$ for any unit
$k$ modulo $p^a$ and any integer $l$. Take a positive multiplier congruent
to $k$ modulo $p^a$ and to $l$ modulo $|Q|$. Setting $k=1,l=0$ shows
that the $x_t$ are distinct. It also gives, for every $y$, a bijection

$$
 I\times B_y\longrightarrow P,\qquad (t,b)\longmapsto b-x_t,
 \qquad B_y=\{b:(b,y)\in B\}.
$$

Two nonzero differences in $P$ with the same first differing position
are unit multiples of one another. Indeed they have the same exact
power $p^i$ dividing them, so divide by it and use the ratio of the two
units modulo $p^{a-i}$. In particular, if steps $t,u$ first differ at
$i$ in $P$, two code points $(b,y),(c,z)$ with $y-z=l(y_t-y_u)$
cannot first differ at $i$ in $P$. Otherwise the scaled list above
would have $b-kx_t=c-kx_u$ and $y-l y_t=z-l y_u$, a collision.

Each step is identified by its active digits, since the first difference
between any two steps occurs at an active position. Within a fixed fiber
each code point is identified by its free digits, by the collision rule
with $l=0$. Consequently

$$
 |I|\le p^{|R|},\qquad |B_y|\le p^{a-|R|}.
$$

The product is $p^a$. Both inequalities are equalities, so every active
word occurs on exactly one step and every free word occurs on exactly
one point of every fiber. The first assertion also shows that at each
occupied prefix the next digit has all $p$ choices at an active level
and one choice at a free level. Indeed two steps agreeing on the lower
active digits must agree on the entire lower prefix.

Fix an active $i$. In the definition of $L_i$ it suffices to take pairs
first differing at $i$. For a pair sharing the digit there as well, use
a third step with the same lower prefix and a different digit there.
Subtracting the two differences through this step gives the original
one.

Proceed by induction on $i$. The lower digits of two code points agree
when the lower free words agree and $y-z\in L_i$, since $L_i\le L_j$
for every earlier active $j$. First fix the whole free word. Changing
$y$ by one of the generators just described preserves digit $i$ by the
collision rule with $l=1$. Thus the digit is constant on each coset.
Next fix $y$ and change the free word without changing its digits below
$i$. The rule with $l=0$ again preserves the digit. This proves the
claimed dependence.

### Sufficiency and enumeration

Assume the criterion. The active words identify steps and are equal in
number to them, so every active word occurs. Construct $B$ from any
family of functions as above. If two representations of the same group
element use distinct steps $t,u$, their first components first differ
at some active $i$. The corresponding code points must first differ
there too, since their difference equals the step difference. But their
lower free digits agree and their second coordinates differ by an
element of $L_i$. The function forces equal digits, a contradiction.
This proves injectivity of $(t,b)\mapsto b-a_t$ and the sizes give
bijectivity.

Each input to each function occurs, and the free word and $y$ identify
the output point. Counting function entries gives $E$ independent
digits. To count through zero, mark the unique step $a_t$ lying in a
given code $B$ and translate $B$ by $-a_t$. This bijects all codes with
$I$ times the codes through zero, even when some codes have nontrivial
periods.

For the cyclic specialization, write the active positions in increasing
order as $\alpha_1,\ldots,\alpha_\ell$. The positions $\nu_r$ in
[Hu et al., §5](https://arxiv.org/pdf/2611.22849v1) are $\alpha_r+1$.
Their power $p^{\nu_r-r}$ counts the lower free words. Their
$\Delta_r$ in (1.3) uses differences divided by $p^{\alpha_r}$,
a unit operation modulo $|Q|$. Thus $\gcd(|Q|,\Delta_r)=[Q:L_{\alpha_r}]$.
This identifies both the functions and the exponent.

## When the code has prime-power size

Now let $P$ be any finite abelian group with $q\nmid|P|$ and
$Q=\mathbb Z/q^a$, with $q$ prime. Suppose the step list is the graph
$(x,f(x))$ of a function $f:P\to Q$. By the [projection theorem](PROOF.md)
every code is a graph $(b(y),y)$ over $Q$. For $1\le j\le a$ put

$$
 K_j=\{u\in P:\ f(x+u)\equiv f(x)\pmod{q^j}\ \text{for all }x\in P\}.
$$

These are nested subgroups, with $K_{j+1}\le K_j$. The exact test on
$b$ is

$$
 y\equiv z\pmod{q^i}\quad\Longrightarrow\quad
 b(y)-b(z)\in K_{i+1}\qquad(0\le i<a).
$$

It follows that

$$
 N_0=\prod_{i=0}^{a-1}|K_{i+1}|^{(q-1)q^i},\qquad N=|P|N_0.
$$

To see the test, interchange the two graph sets and put the cyclic
coordinate first. This preserves unique differences by negating the
represented element. The step list becomes $(y,b(y))$, with every digit
active. The first formula says exactly that digit $i$ of $f$ is constant
on cosets of the subgroup generated by $b(y)-b(z)$ for pairs with a
common prefix of length $i$. Since these subgroups decrease with $i$,
all digits through $i$ are constant on those cosets. This gives the test
in both directions.

The value $b(0)$ is arbitrary. For every $i$, every $0\le r<q^i$ and
$1\le c<q$, choose independently

$$
 b(r+cq^i)-b(r)\in K_{i+1}.
$$

Each nonzero residue occurs on the left as a child exactly once, by
removing its highest nonzero digit. These increments determine the
whole function. For two words sharing their first $i$ digits, the
paths beyond that common prefix use only increments in $K_{i+1}$,
so the test holds. Conversely the test forces each indicated increment.
Set $b(0)=0$ for codes through zero. This gives the product.

For the [72-vertex example](CHAINS.md), the Chinese remainder
isomorphism gives $P=\mathbb Z/9$ and $Q=\mathbb Z/8$. The function
has values $0$ at zero, $4$ at 3 and 6, and $1$ or $7$ on residues
$1$ or $2$ modulo 3 respectively. The three subgroups have orders
$3,3,1$, hence $N_0=3^1\,3^2\,1^4=27$ and $N=243$.

## Formal statements

[HallCyclic.lean](../../lean/HallCyclic.lean) proves the existence
criterion, both counts and the zero counts on failure.
[HallBijection.lean](../../lean/HallBijection.lean) proves the
parametrization. [HallDualRadix.lean](../../lean/HallDualRadix.lean)
gives the dual test, residue interpretation and product count.
[HallCirculant.lean](../../lean/HallCirculant.lean) transfers the
concrete count to the original cyclic graph.
