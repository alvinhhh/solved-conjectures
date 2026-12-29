# Zero-free semigroups with universal Otto conjugacy

[Problem 6.9 of Araújo, Kinyon, Konieczny and Malheiro](https://arxiv.org/pdf/1503.00915v2#page=32)
asks for a description of these semigroups. For the idempotent-free
case we give one fixed cover for each initial alphabet.
The object is cancellative and residually finite, embeds in a group,
has no idempotents, and can be specified independently of its
quotients. We also give a way to extend any semigroup to one of the
semigroups in the question while preserving all its old factorizations.

[Liu and Wang](https://doi.org/10.1080/00927872.2024.2377804)
previously obtained a sufficient condition and proved necessity on
some classes, as reported in the [review of their paper](https://portal.mardi4nfdi.de/wiki/On_some_problems_of_conjugacy_in_semigroups).
We were unable to compare the full text. We include the following
fixed-point argument as background and make no priority claim for it.

## With an idempotent

Otto conjugacy is universal precisely when for every ordered pair
$x,y$ there is some $t\in S$ with $xt=ty$. Indeed, the reverse
equation is obtained by reversing the ordered pair. A newly adjoined
identity can only witness an equal pair, when $t=x$ works internally.

If $S$ has an idempotent then the criterion is simply that **each
left and each right translation has a fixed point**. In fact, for
$e^2=e$ choose $xg=ge$ and $eh=hx$. This gives $x(ge)=ge$ and
$(eh)x=eh$. Conversely, from $xp=p$ and $qy=q$ take $t=pq$.
The converse uses no hypothesis. For example, for a finite table
one can mark fixed points of all translations in one pass, and one
can exclude a zero in the same pass.

In general, universality propagates either kind of fixed point
separately. If $xp=p$ and $yg=gx$ then $y(gp)=gp$, and similarly
on the right. There need not be fixed points of either kind, as the
following construction shows.

## One presentation per alphabet

Choose a nonempty alphabet $A$. Starting with the free semigroup on
$A$, at each stage adjoin **one fresh letter** $t_{X,Y}$ for every
ordered pair of nonempty words on the preceding alphabet, with
the single relation
$$
                  X t_{X,Y} = t_{X,Y} Y.                        \tag{O}
$$
Use new letters at every stage, even for repeated pairs. After
countably many stages call the presented semigroup $V_A$, and
let $\Sigma$ be its entire alphabet. The parameters here are syntactic
words, so this specifies a single presentation without knowing any
answers to a word problem.

**Quotient theorem.** For generating sets of cardinality at most
$|A|$, every zero-free semigroup with universal Otto conjugacy
occurs as $V_A/\theta$, where $\theta$ runs over congruences satisfying
$$
 \text{for each nonempty word } w,\quad
 \text{some }c\in\Sigma\text{ has }
                wc\not\equiv w\ \text{or}\ cw\not\equiv w.       \tag{Z}
$$
Every quotient on the list has the required properties. To specify
just those without idempotents use instead $ww\not\equiv w$ for
every nonempty word $w$. The generating bound refers to the inclusion
of the target in the list. The list can also contain larger generating
ranks, and isomorphism types may repeat. Equivalently, for every
infinite cardinal $\kappa$, taking $|A|=\kappa$ gives exactly the
desired semigroups of cardinality at most $\kappa$.

**Proof.** Two word representatives occur together by a finite stage,
so (O) witnesses the forward equation and the reversed pair supplies
the other. This survives surjections. A class is absorbing precisely
when multiplication by all the generators fixes it on both sides.
Conversely, send $A$ onto a generating set of the target and extend
at each stage by choosing one witness for each new equation. These
assignments yield a surjection. Its kernel satisfies (Z), or the
stronger separation condition if appropriate. Finally
$|\Sigma|=\max(\aleph_0,|A|)$. $\square$

This description allows arbitrary congruences. Its additional content
lies in the structure of the single object $V_A$.

## Properties of the cover

**Theorem.** The semigroup $V_A$ embeds in a group and avoids its
identity. Each element has only finitely many representatives as
nonempty words on $\Sigma$. In particular it is residually finite as
a semigroup. Every homomorphism to a finite group is trivial.

**Proof.** Order the letters at each stage by a well-order and adjoin
one at a time. The extension from an old semigroup $P$ to
$\langle P,t\mid xt=ty\rangle$ preserves the old semigroup and all
its factorizations. The number of $t$ letters is preserved by all
the relations. A zero-count derivation is entirely old. Similarly
no new idempotent can occur. At limits take unions. Thus no subsequent
extension can add word representatives to an old element.

Start with the free semigroup inside the free group. Suppose $P$
is positive inside $G$, meaning $1\notin P$. The [cyclic HNN
construction](COVER.md#2-adjoining-one-pair) gives a positive
embedding of the new semigroup into
$\langle G,t\mid tyt^{-1}=x\rangle$. In detail, a word involving
$t$ with all stable letters positive is reduced. It cannot represent
an element of $G$. Two equal such words have the same number of
$t$ letters. Comparing their old blocks $a_i,b_i\in P\cup\{1\}$
by the junction argument of (3) in that proof gives
$$
          b_i=y^{-d_i}a_i x^{d_{i+1}}\qquad (0\le i\le l),
          \quad d_0=d_{l+1}=0.
$$
The same directed-path proof there uses only (O) in this case, so
these are exactly the positive relations. This proves the embedding
at successor stages. At a limit the groups also form an increasing
union after identification along the embeddings.

For the word assertion induct on the adjunctions. Include the empty
word as the sole representative of $1$. Suppose each old element has
only finitely many word representatives. Every new word has blocks
$$
                        a_0 t a_1 t\cdots t a_l .
$$
Process them from left to right. Before each $t$ remove the largest
possible suffix $x^d$ from the current block in $P\cup\{1\}$ and put
$y^d$ at the start of the next. The exponent has a finite maximum,
since any such suffix provides an old spelling of the block of length
at least $d$. Cancellation determines the remainder. The final block
tuple is unique: if two normalized tuples represent the same element,
the first blocks differ on the right by $x^{d_1}$. Either sign of a
nonzero $d_1$ contradicts normalization in one tuple. Thus $d_1=0$.
Repeat for the successive blocks using the comparison just proved.

For a fixed normalized tuple $(b_0,\ldots,b_l)$ recover all possible
original blocks from right to left. In
$$
                  b_i x^{k_{i+1}}=y^{k_i}a_i,\qquad
                    k_0=k_{l+1}=0,\quad k_i\ge0,
$$
the left side is known at each step. Its old spellings bound $k_i$,
and left cancellation determines $a_i$ once $k_i$ is chosen. This
gives finitely many tuples and finitely many spellings for each.
Factor preservation handles limits.

For distinct elements $u,v$ the set of all their two-sided factors,
including the endpoints, is finite. Indeed each factor appears as a
contiguous nonempty subword in a spelling of $u$ or $v$. The complement
is an ideal. Collapsing that ideal, or using the identity map when it
is empty, gives a finite quotient separating the pair. In contrast,
if the image of $u$ in a group has finite order $m$, (O) applied to
$u,u^m$ makes its image conjugate to the identity. This proves the
last assertion. $\square$

The distinction between finite **semigroup** and finite **group**
quotients is essential. In fact a nontrivial group image of the
enveloping group cannot be abelian, since (O) makes the image of
every generator conjugate to its square.

## Preserving a given semigroup

One can start from **any** semigroup $P$ with its multiplication
table as relations, and use the same adjunctions. The resulting
extension has universal Otto conjugacy, has exactly the idempotents
of $P$, and has no zero: each candidate $w$ is old at some stage
and cannot equal $wt$ with $t$ new. The count argument above did
not require an embedding into a group.

Thus $P$ is closed under taking factors in the extension. In particular
primary, natural and shift conjugacy on old elements are unchanged.
For a primary or shift witness, a product of the two witnesses is
old, so both internal factors are old. For natural conjugacy use
$hxg=y$ instead. A newly adjoined identity in these tests only
gives equality. This yields zero-free examples in which Otto conjugacy
is universal and the three other relations retain their prescribed
restrictions on an arbitrary subsemigroup.
