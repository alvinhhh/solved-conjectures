# A finite count for the strict reversal

A Cayley word uses exactly the letters $1,\ldots,k$ for some $k$.
We count the empty word once. Let $A_n$ and $B_n$ count the length-$n$
Cayley words avoiding $123123$ and $111234$, respectively. An occurrence
is a subsequence with exactly the indicated strict comparisons and ties.
We sum over all alphabet sizes.

**Theorem.** $A_n<B_n$ for every $n\ge 33\,888$.

Here is the finite proof used in [Lean](../../lean/CayleyAnswer.lean).
The [other proof](PROOF.md) uses continuous positions and also finds
the limiting rates. We only need two bounds to separate the counts.

## Count words together with slot assignments

Assign each of the $n$ positions a slot from $0$ through $31$. Read the word
in order of increasing slot, breaking ties by a fixed rule on positions.
For each assignment this permutes the positions independently of the word,
so exactly $A_n$ input words give an output avoiding $123123$. Thus there
are $32^n A_n$ successful pairs of a word and an assignment.

Now fix the input word $w$. For each letter occurring at least twice,
designate two distinct positions bearing that letter. Do this before
assigning slots. Let $r=r(w)$ count these letters. List the $r$ ordered
pairs of slots in increasing order of letter. Each such list has exactly
$32^{n-2r}$ extensions to a full assignment, since the designated
positions are all distinct.

Call a pair *split* if one slot is in each half. Write $x$ for the slot in
the first half and $16+y$ for the slot in the second. Both $x$ and $y$
range from $0$ to $15$. If three split pairs in list order increase
strictly in both coordinates, their first-half copies followed by their
second-half copies give $123123$. Slot ties cannot affect the order of these
six copies. A successful assignment therefore gives a list with no
such triple.

## Bound the number of lists

Color a split pair blue if some earlier split pair is strictly smaller
in both coordinates, and red otherwise. In a list with no forbidden
triple, two pairs of the same color cannot increase strictly in both
coordinates. For red this follows from the definition. For blue, prepend
a witness for the earlier pair.

Specify a grid point by its diagonal $d=x+15-y$ and offset
$k=\min(x,y)$. Conversely $x=k+\max(d-15,0)$ and $y=k+\max(15-d,0)$. The possible offsets on diagonal $d$ run from zero
through $c_d=\min(d,30-d)$. On one diagonal a strict increase of offset
increases both coordinates. Thus the offsets for each color and diagonal
are weakly decreasing.

Keep a cap for each of the 62 color-diagonal combinations, initially
$c_d$. Reading a split pair replaces its cap $c$ by an offset
$0\le k\le c$. The orientation, color, diagonal and offset determine
the ordered pair of slots. A nonsplit pair leaves the caps alone.
We may count every sequence of allowed choices, even if some colors
do not agree with the rule above.

Give a state weight $W=4^{\sum c}$, summing over its current caps.
The initial weight is $4^{450}$, since
$\sum_{d=0}^{30}c_d=225$. For a fixed orientation, color and diagonal,
the sum of the successor weights is at most

$$
 W\sum_{k=0}^c4^{k-c}\le \frac43 W.
$$

The $2\cdot16^2=512$ nonsplit pairs each contribute $W$. All choices
together contribute at most
$(512+2\cdot2\cdot31\cdot4/3)W\le 682W$.
After $r$ steps every final weight is at least one, so the number of
lists is at most $4^{450}682^r$. Dividing by $1024^r$, the fraction
of assignments that can succeed for $w$ is at most
$2^{1058}(2/3)^r$. We rounded $4^{450}=2^{900}$ up to use the same
constant as the other proof.

Comparing the two counts of successful pairs and canceling $32^n$ gives

$$
 A_n\le 2^{1058}\sum_w (2/3)^{r(w)}.
$$

## Delete the smallest letter

Let $U_n$ be the sum on the right without the factor $2^{1058}$,
divided by $n!$. Let $D_n$ be the number of words with all multiplicities
at most two, also divided by $n!$. Both start at one. In a nonempty
word, choose the $j$ positions of the smallest letter. Removing them
and lowering each remaining letter by one gives an arbitrary Cayley
word on the other positions. This operation is reversible. The
$\binom nj$ choices, after normalization, leave a factor $1/j!$.

For $U_n$ the removed letter contributes $b_1=1$ or $b_j=2/3$ for
$j\ge2$. Hence for $n>0$,

$$
 U_n=\sum_{j=1}^n\frac{b_j}{j!}U_{n-j}.
$$

Put $t_j=b_j(3/4)^j/j!$. For $j\ge3$ we have
$t_{j+1}\le(3/16)t_j$, so every finite sum starting at $t_3$ is at most
$4t_3/3$. Indeed $1+(4/3)(3/16)\le4/3$. Now
$t_1+t_2+4t_3/3=3/4+3/16+1/16=1$. Induction in the recurrence gives
$U_n\le(4/3)^n$.

For $D_n$ only $j=1,2$ contribute. Thus $D_0=D_1=1$ and
$D_{n+2}=D_{n+1}+D_n/2$. Since $(15/11)^2\le15/11+1/2$, induction
gives $D_n\ge(11/15)(15/11)^n$. These words cannot contain the three
equal letters required by $111234$, so $B_n/n!\ge D_n$.

Finally $(45/44)^{32}>2$ by integer arithmetic. For
$n\ge32\cdot1059=33\,888$, we have $(11/15)(45/44)^n>2^{1058}$.
Consequently

$$
 \frac{A_n}{n!}\le2^{1058}(4/3)^n
 <(11/15)(15/11)^n\le\frac{B_n}{n!}.
$$

The two patterns have the same length and maxima $3<4$. This reverses
the proposed inequality in [Packman's question, p. 13](https://zenodo.org/records/25477663/files/Wilf_invariants_JCMCC_R1_updated.pdf#page=13).
