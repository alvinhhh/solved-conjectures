# Automaticity estimates for binomial representatives

[Statement and sources](README.md) · [All orders at least three](STREAM.md) · [Cubic bound](CUBIC.md) · [Verification](README.md#verification)

The [higher-order proof](STREAM.md) uses a finite grid of rounded polynomial positions and proves the general bound for every ordered alphabet with at least two letters. At order three the [common-cut construction](CUBIC.md) gives a further cubic estimate without a logarithmic denominator. This page gives the quintic estimate at order two, the deterministic upper bounds and the comparison with the published tables.

## Ternary order two

Use the ordered alphabet $C<B<A$ (respectively $1,2,3$). Two words are 2-binomially equivalent if all scattered-subword counts of length at most two agree. Equivalently one needs the three letter counts and one count for each unordered pair of distinct letters, with an order chosen for each pair. Indeed, the two orders sum to the product of the letter counts, and the equal-letter counts are binomial coefficients.

Let $L$ contain the lexicographically least word of every class and no other words. To avoid confusion with the letter $C$, write $H$ for the length cap called $C$ in [Lejeune, Rigo and Rosenfeld, §6, p. 20](https://arxiv.org/pdf/2001.11732v1#page=20). Write $A_L(H,t)$ for the number of different sets
$$
\{z: |z|\le H-t,\ uz\in L\},\qquad |u|\le t.
$$
These are exactly the truncated residuals in their question since $|uz|\le H$ automatically. Here $0\le t\le H$ and $m=\min(t,H-t)$.

**Theorem.** For $N=\lfloor m/102\rfloor\ge3$,
$$
A_L(H,t)\ge N^5.
$$
Thus the residual count is $\Omega(m^5)$, including for every fixed ordered alphabet of size at least three by restriction to three letters. Indeed letter counts forbid equivalent words from introducing a new letter. A deterministic finite automaton correct through length $H$ must have $\Omega(H^5)$ states since a pair of prefixes reaching the same state agrees on every allowed test suffix. Take $t=\lfloor H/2\rfloor$. These estimates address the question in §6 of the cited paper. Section 7 below supplies an upper bound with exponent eight for the ternary alphabet. The quintic bound uses determinism and variable input lengths. Section 6 gives a weaker bound under both relaxations.

## 1. Prefixes and suffixes

Choose parameters independently as follows.
$$
\begin{aligned}
 &1\le q\le N,\qquad 2N+1\le b\le4N-1\quad (b\text{ odd}),\\
 &24N\le a\le32N\quad (8\mid a),\qquad
 2\le d\le2N\quad (2\mid d),\qquad 3N+1\le h\le4N.
\end{aligned}
$$
There are at least $N^5$ choices. In particular $0<d<h<a$. Use the prefix and test suffix
$$
u=B^q A^{a-h} B A^h B^{b-1} C^2 A^d,
\qquad z=A^f B^e,
\qquad 0\le f\le96N,\quad 0\le e\le6N.
$$
The prefix length is $q+a+b+2+d\le39N+2$, and $|z|\le102N$, so every test is allowed. Write $D=d+f$. Call a test rejected if $uz\notin L$.

## 2. The cost of a lexicographically smaller word

Write any equivalent word in the form $w_0 C w_1 C w_2$, where each $w_k$ uses only $A,B$. Counting $A,B,CA,CB$ forces the numbers in the three zones to be
$$
\begin{array}{c|ccc}
 &0&1&2\\ \hline
 A & a-i&2i&D-i\\
 B & b+q-j&2j&e-j
\end{array}
\quad
0\le i\le\min(a,D),\quad 0\le j\le\min(b+q,e).
$$
For example $2D=|w_1|_A+2|w_2|_A$ forces $|w_1|_A$ even, giving the first row. These constraints leave only the scattered count of $BA$ to match. Its target is $(b+q)D+qa+h$. The pairs crossing zones contribute
$$
(b+q-j)(D+i)+2j(D-i)=(b+q)D+(b+q)i+Dj-3ij.
$$
Consequently the sum of the internal $BA$ counts must equal
$$
T=q(a-i)+h-bi-Dj+3ij. \tag{1}
$$
A binary zone with $x$ letters $A$ and $y$ letters $B$ realizes every integer count from $0$ through $xy$. Starting with $A^xB^y$, repeatedly swap an adjacent $AB$ to $BA$ until reaching $B^yA^x$. Each swap increases the count by one.

For a lexicographically smaller word, the first zone alone costs at least
$$
q(a-i)+\max(0,h-i).
$$
If $i=a$ this bound is zero. Otherwise there is an $A$ in the first zone, and at least $q$ leading $B$'s are necessary because $A>B$. An extra leading $B$ pays $a-i\ge h-i$. With exactly $q$ leading $B$'s, the initial run of $A$'s cannot exceed $a-h$, since the next letter in the original word is $B$. If $i<h$, at least $h-i$ letters $A$ therefore follow another $B$ within this zone.

When $i=j=0$ there is no smaller word. Indeed the budget $qa+h$ forces exactly $q$ leading $B$'s in any candidate for a smaller word, since $h<a$. The first $B$ thereafter must follow exactly $a-h$ copies of $A$, using the remaining $h$ pairs. Every other internal pair count is then zero, forcing the original word. Thus rejection requires
$$
bi+Dj-3ij\le\min(i,h),\qquad i,j>0. \tag{2}
$$
Here $i=0$ forces $j=0$ since $D>0$, and $j=0$ forces $i=0$ since $b>1$.

## 3. Two observable thresholds

Set $e_0=(b-1)/2$. Because $D\ge i$, the left side of (2) is at least $(b-2j)i$. Hence no test with $e<e_0$ is rejected. For $e=e_0$, (2) forces $j=e_0$ and equality in both bounds, whence $D=i\le h$. Conversely, if $D\le h$, put $i=D$, $j=e_0$ and use
$$
w_0=B^q A^{a-h} B A^{h-D} B^{b-j-1},
\qquad w_1=A^{2D}B^{2j},\qquad w_2=\varepsilon.
$$
The internal count $q(a-D)+h-D$ is precisely (1). The second run of $A$'s is shortened by $D>0$, and its following letter is smaller than $A$. This gives a smaller word. Thus $e_0$ is the first $e$ at which rejection occurs, since $d<h$. At this value the largest rejected $f$ is $h-d$.

For $e\ge e_0+1$, put $J=\min(e,b+q)$ and $M=ab-h$. We claim that the largest rejected $f$ is
$$
F(e)=3a-d-\left\lceil M/J\right\rceil. \tag{3}
$$
Indeed $2J\ge b+1$ gives $M/J\le2a$, so the claimed value corresponds to $D\ge a$. It is therefore sufficient to check rejection for $D\ge a$. In that range (2) implies $3j>b$ because $Dj\ge a>h$. Replacing $i$ by $a$ can only decrease the left side of (2), giving $M\le(3a-D)j$. Since $M>0$, this implies $M\le(3a-D)J$.

Conversely if $D\ge a$ and $M\le(3a-D)J$, take $i=a$, $j=J$. The first zone is $B^{b+q-J}$. If this is shorter than $B^q$, the next letter $C<B$ makes the word smaller. Otherwise after $q$ letters the next letter is $B$ or $C$, both below $A$. Use $A^{D-a}B^{e-J}$ in the final zone. The required internal count $(3a-D)J-M$ lies between $0$ and $3aJ$, so it can all be placed in the middle zone with $2a$ letters $A$ and $2J$ letters $B$. This proves (3), and $F(e)<3a\le96N$ ensures that its maximum is visible in the stated tests. No characterization of tests with $D<a$ is needed for (3).

## 4. Recovering all five parameters

The residual gives $b=2e_0+1$ and $r=h-d$ by the first threshold. The second threshold is strictly increasing from $e_0+1$ through $b+q$, then constant. Indeed for consecutive denominators $j,j+1\le b+q$ the drop in $M/j$ is $M/(j(j+1))>1$, since $M\ge48N^2$ and $b+q\le5N$. The plateau starts before $6N$, so it determines $q$.

Suppose two choices give the same residual. Use $c=3a-d$ and write $\Delta$ for differences of their parameters. At $e_1=(b+1)/2$ and $e_2=b$, equality in (3) yields
$$
|\Delta c-\Delta M/e_i|<1.
$$
Subtracting gives $|\Delta M|<2b(b+1)/(b-1)\le3b$ and hence $|\Delta c|<4$. Since $M=(b-3)a+c-r$ with common $b,r$, it follows that
$$
(b-3)|\Delta a|<3b+4\le8(b-3)
$$
for $b\ge7$. Both choices of $a$ are multiples of eight, so $\Delta a=0$. Now $\Delta M=\Delta c$, and the estimate at $e_2=b$ gives $|\Delta c|<b/(b-1)<2$. The even spacing of $d$ forces $\Delta d=0$, and $r$ then determines $h$. The prefixes are pairwise distinguishable, proving the theorem.

## 5. A separate cubic bound for the singleton language

Let $S$ be the words alone in their 2-binomial class. For $a,b,d>0$, $d\le a$ and even $b$, take $u=A^a B^b C^2 A^d$ and use the same suffix $A^fB^e$. This is the previous allocation with $q=h=0$, replacing the entire first zone by $A^aB^b$. In the unchanged allocation the zero internal budget forces the original word. In any other allocation the exact condition for a second word is
$$
bi+Dj\le3ij,\qquad 1\le i\le\min(a,D),\quad 1\le j\le\min(b,e).
$$
Necessity follows from the budget, and sufficiency follows by using internal count $3ij-bi-Dj\le4ij$ entirely in the middle zone. Such a word is always lexicographically smaller since the first run of $A$'s is shortened. Therefore the singleton and least-representative tests agree on this family.

The inequality implies $j\ge b/2$ since $D\ge i$. At $e=b/2$ it forces $j=b/2$ and $D=i$, and conversely that choice works whenever $D\le a$. At $e=b$ feasibility is equivalent to $D\le2a$, since dividing by $ij$ gives $b/j+D/i\le3$, and $j=b$, $i=\min(a,D)$ suffice. The first rejected $e$ thus determines $b$, and the last rejected $f$ at these two values gives $a-d$ and $2a-d$. Taking $N\le a<2N$, $1\le d\le N$, and $b=2,4,\ldots,2N$ proves $A_S(H,t)=\Omega(m^3)$, with the same cubic bound for $L$ already on this smaller family.

## 6. Nondeterministic automata at one length

For either $L$ or $S$, even a nondeterministic finite automaton required to be correct only on inputs of length exactly $n$ needs $\Omega(n)$ states. Put $K=\lfloor(n-1)/3\rfloor$ and take all $1\le i\le K-2$ such that $i\equiv n-1\pmod 2$. Set
$$
b_i=2i,\qquad d_i=(n-2K-i-1)/2,\qquad a_i=d_i+K-i-1,
$$
$$
u_i=A^{a_i}B^{b_i}C^2A^{d_i},\qquad z_i=A^{K-i}B^i.
$$
The choice of parity and $n-1\ge3K$ give integral $d_i\ge1$, and $a_i>d_i$. Each prefix has length $n-K$ and each suffix length $K$. The diagonal word $u_i z_i$ is accepted since $e=b_i/2$ and $D=a_i+1$ in §5. For $i<j$ the word $u_i z_j$ has $D=d_i+K-j\le a_i$ and $e=j\ge b_i/2$. Thus the allocation in §5 with changes $D$ and $b_i/2$ makes this word rejected by both languages.

Fix an accepting path for each diagonal word. If two such paths pass through the same state after their prefixes, one may splice the prefix path of the smaller index to the suffix path of the larger index. This accepts a rejected word of length $n$, a contradiction. The states at these cuts are therefore distinct. There are at least $\lfloor(K-2)/2\rfloor$ of them for $K\ge2$.

## 7. An upper bound without summing over lengths

Let $G(s)=|L\cap\{A,B,C\}^s|$. Then
$$
A_L(H,t)\le 1+G(t)\le 1+(t+1)^2(t^2+1)^3.
$$
There is also a deterministic automaton correct through length $H$ with at most $1+G(H)$ states.

Indeed 2-binomial equivalence is preserved by adjoining a fixed word on either side, and the fixed word can be cancelled. For a pair of letters $x,y$, the scattered count in a concatenation $uv$ is the sum of the two internal counts and $|u|_x|v|_y$. This gives both properties by handling single letters first. A prefix outside $L$ has empty residual because a smaller equivalent prefix can replace it. Also $Cw\in L$ exactly when $w\in L$. A smaller competitor for $Cw$ must itself begin with the least letter $C$, which can be cancelled.

We may thus discard all leading copies of $C$ without changing any residual. Among lengths at most $t$, the remaining accepted prefixes are in bijection with the accepted words of length exactly $t$, by padding on the left with $C$. This proves the first inequality. For the second, a class at length $t$ is determined by two letter counts and three pair counts. Here is the equivalent [padded automaton](../../lean/RowsMachine.lean). Its states are the least words of length $H$ and a rejecting sink. Start with $C^H$. From a word state, remove the first letter, append the input letter and keep the result if it is a length-$H$ least word. Otherwise enter the sink and stay there. All word states accept. For $|u|\le H$, induction gives state $C^{H-|u|}u$ if $u\in L$, and the sink otherwise. Indeed, before each step up to the horizon the word state has a leading $C$ available, and deleting it preserves the test. The starting state is valid even at $H=0$.

In particular, at $t=\lfloor H/2\rfloor$ the lower and upper estimates for the ternary least-representative residual count have exponents five and eight respectively. The exponent eight is also an upper bound for deterministic automaticity through length $H$. The cancellation and padding argument applies to least representatives for any fixed positive binomial order on a nonempty finite ordered alphabet, by splitting longer scattered patterns at the concatenation point and cancelling in increasing order of pattern length.

For any fixed order $k$ and alphabet size $Q$, counting possible values for each scattered count in a length-$t$ word gives
$$
G(t)\le\prod_{j=1}^k\left(1+\binom tj\right)^{Q^j}.
$$
For binary order three, let $p_i$ be the number of zeros before the $i$-th one. At fixed length it is enough to record the number of ones, $\sum_i p_i$, $\sum_i i p_i$ and $\sum_i p_i^2$, as shown in [the three-moment calculation](HIGHER.md#three-moments). With $N$ zeros and any $R$ ones indexed from $1$ through $R$, the counts of $011$ and $110$ are $\sum_i(R-i)p_i$ and $\sum_i(i-1)(N-p_i)$. The other formulas are unchanged, including when the sums are empty. Hence $G(t)\le(t+1)(t^2+1)(t^3+1)^2$. The same counting arguments with $H$ in place of $t$ bound the numbers of states in the respective automata.

There is also a direct verification of the last bound using [products of scattered counts](../../lean/RowsShuffle.lean). Write $[p]$ for the number of occurrences of $p$ in the word. At fixed length, $[0]$ gives $[1]$. The identities
$$
[a][b]=[ab]+[ba]+\mathbf 1_{a=b}[a],
$$
$$
[a][bc]=[abc]+[bac]+[bca]+(\mathbf 1_{a=b}+\mathbf 1_{a=c})[bc]
$$
follow by placing the singled-out position in a gap or on an already selected position. Thus $[01]$ fixes all remaining pair counts. The second identity with $a=b=c$ gives both constant triples. Given $[001]$ and $[011]$, the products $[0][01]$ and $[1][01]$ give $[010]$ and $[101]$. Finally $[0][10]$ and $[1][10]$ give $[100]$ and $[110]$. This proves that four counts suffice, with ranges bounded respectively by $t,t^2,t^3,t^3$ inclusive of both zero and the upper endpoint.

## 8. The two sample tables

[The preprint, §6, p. 20](https://arxiv.org/pdf/2001.11732v1#page=20) and the [journal manuscript, p. 22](https://orbi.uliege.be/bitstream/2268/249124/1/LejeuneRigoRosenfeld-ijacVersion2.pdf#page=22) use prefixes of length **at most** $t$ and suffixes of length at most $H-t$. The empty word is alone in its class. Computing $A_L(H,t)$ under this definition gives the following rows.

| Alphabet and order | Horizon and cuts | Printed values | Displayed definition |
| --- | --- | --- | --- |
| Binary, order three | $H=15$, $t=1,\ldots,9$ | 1, 3, 5, 9, 16, 27, 49, 88, 154 | 2, 4, 8, 15, 29, 52, 97, 179, 308 |
| Ternary, order two | $H=9$, $t=1,\ldots,6$ | 1, 4, 8, 19, 42, 62 | 3, 9, 22, 50, 89, 107 |

Already at $t=1$ the difference has short witnesses. On $0<1$, the suffix $000110$ gives an accepted word after $0$ and a rejected one after $1$. The word $0000110$ is uniquely determined by its counts, since its zero ranks are $(4,4)$ and their sum and sum of squares are fixed. The word $1000110$ has the smaller equivalent $0110001$, by the same three moments. On $1<2<3$, the suffixes $112$ and $113$ give acceptance pairs $(1,1),(0,1),(1,0)$ after the respective letters. In particular $2112$ and $3113$ can be replaced by $1221$ and $1331$. In every accepted case the pair counts force the displayed word. The empty prefix gives the row of the least letter by §7.

A second convention reproduces every printed value. Let $B(H,t)$ use prefixes of length **strictly less** than $t$, still including the empty prefix, and use $L\setminus\{\varepsilon\}$ for acceptance. Leave the suffix bound at $H-t$. Then
$$
 B(H,1)=1\quad (H\ge1),\qquad
 B(H,t)=1+A_L(H-1,t-1)\quad(2\le t<H).
$$
Indeed the prefix and suffix sets in the second identity agree. Removing $\varepsilon$ changes only the row of the empty prefix. Its old row remains present at the least letter. Its new row contains the least letter and excludes $\varepsilon$, whereas every nonempty prefix has an empty row or accepts $\varepsilon$. This proves the identity. The [formal identity](../../lean/StreamConvention.lean) gives the same growth estimates under the two conventions in the interior. Their numerical agreement under this change does not establish which computation produced the original tables.

[The finite checker](verify.py) generates every word up to each horizon, retaining the lexicographically first word for each complete signature. It counts continuation sets both by explicit splitting of words and by recursively assigning identical labels to equal truncated subtrees. The tests also check the second convention. These calculations are independent of the universal bounds.
