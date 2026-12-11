# A linear bound with sharp leading coefficient for the mapped asymptotic critical exponent

[Result and references](README.md) · 11 December 2026 · Unrefereed

Eva Foster, Aleksi Saarela and Aleksi Vanhatalo, [Mapped Exponent and Asymptotic Critical Exponent of Words](https://arxiv.org/pdf/2506.04091v2), §4, p. 25, Open problem 2, ask for the supremum below and conjecture linear growth. We prove the conjectured asymptotic growth and determine its leading coefficient. The exact value for general alphabet size remains undetermined here.

For a nonempty finite word let its exponent be length divided by least period. For a right-infinite word let $A(w)$ be the limsup, over lengths tending to infinity, of the largest exponent of a factor of that length. Over an alphabet of size $n\ge2$ put
$$
F(n)=\sup_{w:A(w)<\infty}\frac{\sup_h A(h(w))}{A(w)},
$$
where $h$ ranges over injective free monoid morphisms to a fixed finite alphabet with at least two letters. The notation in the source is $\mathrm{ACE}$ and $\mathrm{ACE}_I$. For each fixed morphism the length limsup is taken first. No recurrence or frequency hypothesis is imposed. Then
$$
\boxed{2n-3\le F(n)\le 2n},\qquad \lim_{n\to\infty}F(n)/n=2.
$$
The source's Theorems 3.11 and 3.13 give a quadratic upper bound and a lower bound of $n/2$ for even $n$. The upper and lower estimates below are independent. For $n=2$, Theorem 3.19 gives an upper bound of two on the ratio. Theorem 3.22 with integer parameter one gives ratios at least $(2-\delta)/(1+\lambda)$ for arbitrarily small positive $\delta,\lambda$, so $F(2)=2$ is already known.

## 1. Upper bound

Fix an injective morphism $h$, let $M=\max_a |h(a)|$, and write $A=A(w)<\infty$. Every image is nonempty. Mark the cuts between successive letter images in $h(w)$.

**A bounded-period observation.** Arbitrarily long factors of bounded least period cannot occur in $h(w)$. Indeed, for a periodic interval of period $p$, classify the cuts in the interval by their residue modulo $p$. Between consecutive cuts of one residue, the source blocks have images that are positive integer powers of the same length-$p$ word. These images commute, so injectivity implies the source blocks commute pairwise. Hence they are powers of a common nonempty word. To see this, fix one block $D$. Every nonempty word commuting with $D$ is a prefix of the infinite repetition of $D$, by commuting it past enough copies. A shortest nonempty word commuting with $D$ thus prefixes every other one. Cancelling this prefix leaves a word still commuting with $D$. Iteration gives the assertion. With $r\ge2$ such cuts their concatenation has exponent at least $r-1$. If $p$ stays bounded and interval length diverges, some residue has unboundedly many cuts since successive cuts have distance at most $M$. This contradicts finite $A$. This also proves the observation for any sequence of subintervals with lengths tending to infinity. Compare the source's Lemma 3.4.

Set $B=n(\lfloor A\rfloor+1)$. Suppose $A(h(w))>B$. There are factors of lengths $L\to\infty$ and least periods $p$ with $L>(B+\delta)p$ for a fixed $0<\delta<1$. By the observation $p\to\infty$. The prefix of length $\lfloor\delta p\rfloor$ occurs at offsets $0,p,\ldots,Bp$ in each such factor. Trim $M$ letters from both ends of each of these identical windows, leaving copies of a word $v$. The least period of $v$ eventually exceeds $M$.

By the [critical factorization theorem](https://igm.univ-mlv.fr/~berstel/Mps/Travaux/A/1983-2CriticalFactLothaire.pdf), Lothaire, Ch. 8, Thm. 8.2.1, there is an internal cut of $v$ whose shortest cross factor has length equal to its least period. A cross factor is a nonempty word suffix-comparable with the part on the left and prefix-comparable with the part on the right. Thus no cross factor at this cut has length at most $M$.

The use of a critical position to distinguish coverings is classical (Lothaire §8.3, Theorem 8.3.1 and Lemma 8.3.2, also Foster–Saarela–Vanhatalo, Theorem 3.7). We will collect all the aligned starts simultaneously.

At this cut in each copy, record the source letter whose image covers the first symbol to the right, and the offset of the cut from the beginning of that image. **Equal letters force equal offsets.** In fact, if the same image $H$ occurs at offsets $s<t$, the nonempty segment $H[s:t]$ (zero-based, end excluded) is immediately to the right of the cut in the first copy and immediately to its left in the second. The untrimmed windows agree and have the necessary margins. That segment is a cross factor even if it extends past an edge of $v$, a contradiction.

Of $B+1$ recorded letters at least $\lfloor A\rfloor+2$ are equal. Their tile starts are cuts inside the periodic factor, all congruent modulo $p$. Applying the commuting-block argument to these cuts gives a source factor of exponent at least $\lfloor A\rfloor+1$, of length at least $p/M\to\infty$. This contradicts $A$. We have proved
$$
A(h(w))\le n(\lfloor A(w)\rfloor+1).
$$
Since $A\ge1$, taking suprema gives $F(n)\le 2n$. The bound is uniform in $h$ even though the window length at which the argument applies depends on $h$.

## 2. Lower bound

For $n=2$ even a renaming into two target symbols gives the required lower bound one. Otherwise let $d=n-1\ge2$ and choose an arbitrary positive integer $T$. Use letters $x,y_0,\ldots,y_{d-1}$ and the binary morphism
$$
h(x)=a^d,\qquad h(y_i)=a^i b a^{d-1-i+dT\,\mathbf1_{i\ne0}}.
$$
It is injective. The length of the initial run of $a$'s before the first $b$, divided by $d$, gives the number of leading $x$'s as quotient and the index $i$ as remainder. Remove these letters' complete images and repeat. A remaining unary tail decodes uniquely.

Choose a binary infinite sequence $u$ with $A(u)=1$ by [Cassaigne, Theorem 2.4](https://www.numdam.org/article/ITA_2008__42_4_701_0.pdf), also the source's Theorem 3.12. Split it into successive chunks $U_j$ of lengths $j=1,2,\ldots$. Form the source word $w_T$ by concatenating stages in increasing order of $j$. Stage $j$ consists of $2d-1$ blocks with indices
$$
1,2,\ldots,d-1,0,1,2,\ldots,d-1.
$$
For each index $i$, encode the bits $e$ of $U_j$ in order by
$$
y_i x^{e+T\,\mathbf1_{i=0}}.
$$
Append one extra $x$ at the end of **each** block of index $d-1$. Call the $y_i$ letters markers.

For $Q_j=(\prod_{e\text{ in }U_j} b a^{d-1+dT+de})a$ (product in reading order), the image of stage $j$ is exactly
$$
a Q_j^{2d-1}.
$$
Indeed, the trailing run after the $b$ for bit $e$ has length $d-1+dT+de-i$ before any extra $x$. Within a block the next marker contributes $i$ leading $a$'s. At a block change this contribution increases by one, with the extra $x$ compensating the wrap from $d-1$ to zero. The final extra $x$ gives the same total for the last gap, and the first marker contributes one leading $a$. This proves $A(h(w_T))\ge 2d-1$.

### Bounding the input exponent

For $p\ge1$ let $R(p)$ be the maximum length of equal factors of $u$ starting at distinct positions at distance at most $p$, allowing length zero. Then $R(p)$ is finite and $R(p)=o(p)$. Indeed a match of length $m$ at distance $q$ gives a factor of length $m+q$ and period $q$. Unbounded matches at bounded $q$, or $m\ge\epsilon p$ along unbounded $p$ with $q\le p$, contradict $A(u)=1$.

Consider a match of length $m$ in $w_T$ at positive distance $p$, with overlaps allowed. The two matched intervals have identical marker lists, including all indices and relative positions.

* Neither interval can meet markers $y_0$ from two different stages. Otherwise it contains the last $y_0$ of a stage $j$ and first $y_0$ of stage $j+1$. The positive number of intervening nonzero markers is $(d-1)(2j+1)$, unique to that transition. The translated pair would therefore be the identical pair, impossible at positive distance.
* Consequently each interval meets markers in at most three stages. Four stages would contain two complete middle stages. Split the matched marker lists at every block boundary of either list. There are at most $6(2d-1)$ pieces. In each piece, the two runs have the same index $i$ and correspond to consecutive bit positions of $u$. Discard the last marker of each piece for the comparison of bits. For every other marker the number of $x$'s up to the next marker gives its bit after subtracting $T\mathbf1_{i=0}$. No end correction affects this comparison.
* For a piece starting at **distinct** bit positions, their distance in $u$ is at most $p$. Within one stage this holds within the same block by counting markers. In distinct blocks of the same index in one stage the entire zero block intervenes, so $p\ge Tj$ while the bit distance is below $j$. Across stages $j<k$, count the remaining markers from the first position through its block end, at least one full block for every intermediate stage, and the markers preceding the second position in its block. Their total is at least the forward distance in $u$ and at most $p$. Thus each such piece has at most $R(p)+1$ markers.
* A piece starting at **identical** bit positions must compare the two copies of a nonzero index in a single stage $j$. The full zero block lies between them, so $p\ge Tj$ and the piece has at most $j\le p/T$ markers. These markers have at most two following $x$'s apiece, even with the correction.

The first interval has at most $T+2$ initial $x$'s and every marker has at most $T+2$ following $x$'s. Consequently
$$
m\le T+2+6(2d-1)\left[(T+3)(R(p)+1)+3p/T\right].
$$
This also bounds matches for each fixed $p$. For factors with lengths tending to infinity their least periods $p$ therefore tend to infinity. Using $m=L-p$ for length $L$ and then taking a limsup for fixed $d,T$ proves
$$
A(w_T)\le 1+18(2d-1)/T.
$$
For each fixed $d,T$ this gives $F(n)\ge (2d-1)/(1+18(2d-1)/T)$. Letting $T\to\infty$ gives $F(n)\ge2d-1=2n-3$. No exchange of a limit in factor length with a supremum over morphisms is needed.

## Checks and scope

The accompanying [verification program](verify.py) tests the exact stage identity and decoding (including doubled stages) on all 7,112 combinations of $2\le d\le8$, $T\in\{1,2,5,11\}$ and nonempty binary chunks of length at most seven. The asymptotic statements use the proof above.
