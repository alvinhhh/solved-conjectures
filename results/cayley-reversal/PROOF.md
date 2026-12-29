# A strict reversal in Cayley pattern avoidance

Let $A_n(p)$ count all length-$n$ words whose support is $[k]=\{1,\ldots,k\}$ for some $k$, with no subsequence order-isomorphic to $p$. Positions are [strictly increasing](https://ajc.maths.uq.edu.au/download/94/ajc_v94_p267.pdf#page=14), and ties in value must be preserved. The host maximum $k$ is summed over. We count the empty word once.

**Theorem.** For every $n\ge 33\,888$,
$$
 A_n(123123)< A_n(111234).
$$
Both patterns have length six, and $3<4$ are their respective maxima. Thus the unrestricted-total reading of Cerbai, Claesson, Ernst and Golab's Conjecture 8.8 fails even with a strict inequality in its hypothesis. The bound is sufficient. No minimality is asserted.

The [finite proof](GENERAL.md) and its [Lean formalization](../../lean/CayleyAnswer.lean) give the same threshold. This argument uses a finer grid to study the limiting rates as well.

## A probability bound for fixed multiplicities

Fix positive multiplicities $(c_1,\ldots,c_k)$ summing to $n$, and let $r$ count the letters of multiplicity at least two. Distinguish all copies and give each copy an independent uniform position in $[0,1)$. Read the labels in order of position. Almost surely there are no ties. Each word of this content has the same probability because it arises from exactly $\prod_i c_i!$ orders of the distinguished copies.

For each of the $r$ letters choose two designated copies *before* sampling. Call a letter split if the two positions fall in opposite halves of the unit interval. These events are independent with probability $1/2$. Conditional on the set of split letters, divide each half into $L=24$ equal slots. In increasing label order record the slot numbers $(x_i,y_i)\in[L]^2$ of the left and right copies of each split letter. The pairs are independent and uniform on the square, since either orientation of the two copies gives the same conditional law.

If $i<j<k'$, $x_i<x_j<x_{k'}$ and $y_i<y_j<y_{k'}$, then these six copies, read from left to right, realize $123123$. Indeed all three left copies precede all three right copies. Avoidance therefore implies the absence of such a triple.

**Counting lemma.** Among sequences of $s$ pairs in $[L]^2$, at most
$$
 2^{2(L-1)^2}\bigl(4(2L-1)\bigr)^s
$$
lack such a triple.

Assign each index the length of the longest subsequence ending there strictly increasing in both coordinates. This length is 1 or 2. Record it together with $d=y_i-x_i$ as the type of the index. There are $2(2L-1)$ types. Within one type, the $x$'s are weakly decreasing, since a later larger $x$ would have a larger $y$ too, and would extend a longest subsequence. For a fixed type of difference $d$, there are $h=L-|d|$ possible $x$'s, and $y$ is determined by $x$. A type used $t$ times thus has at most
$$
 \binom{t+h-1}{h-1}\le 2^{t+h-1}
$$
possible lists. Once the type sequence and all lists are known, the pairs are recovered uniquely. Multiply the bounds over types and use
$$
 \sum_{\text{types}} (h-1)=2\sum_{d=1-L}^{L-1}(L-|d|-1)=2(L-1)^2.
$$
Counting all type sequences gives the lemma, including $s=0$.

Consequently the conditional probability of avoidance is bounded by $2^{1058}(188/576)^s$ when there are $s$ split letters. Averaging over the binomial count of splits bounds the unconditional probability by
$$
 2^{1058}\left(\frac12+\frac{94}{576}\right)^r
 =2^{1058}\left(\frac{191}{288}\right)^r
 \le 2^{1058}(2/3)^r.
$$
Only the designated copies were used to force an occurrence. Extra copies cannot invalidate one.

## Summing over all maxima

Set $w_1=1$ and $w_j=(2/3)/j!$ for $j\ge2$. Let $B_n$ be the sum of $\prod_i w_{c_i}$ over all ordered compositions of $n$, including the empty composition for zero. There are $n!/\prod_i c_i!$ words of each content, and every Cayley word has exactly one positive content vector. The preceding estimate gives
$$
 A_n(123123)/n!\le 2^{1058} B_n.
$$
We have $B_0=1$ and $B_n=\sum_{j=1}^n w_j B_{n-j}$ for positive $n$. At $z=3/4$, successive terms of the tail starting at $j=2$ have ratio at most $z/3=1/4$, so
$$
 \sum_{j\ge1} w_j z^j\le \frac34+\frac23\,\frac{(3/4)^2}{2(1-1/4)}=1.
$$
Induction yields $B_n\le (4/3)^n$.

In the other direction every word with letters appearing at most twice avoids $111234$. The normalized count $D_n$ of these words, divided by $n!$, has $D_0=D_1=1$ and
$$
 D_n=D_{n-1}+\tfrac12D_{n-2}\quad(n\ge2)
$$
by separating the first part of the content. Hence $D_n\ge (15/11)^{n-1}$, since $(15/11)^2\le 15/11+1/2$ and both initial inequalities hold.

Finally $(45/44)^{32}>2$, by direct integer comparison. Thus for $n\ge 32\cdot1059$,
$$
 \frac{A_n(111234)}{A_n(123123)}
 \ge \frac{11}{15}\,2^{-1058}(45/44)^n
 >\frac{22}{15}>1.
$$
The denominator is positive because permutations avoid a pattern containing a repeated letter. This proves the theorem.

## Exact exponential rates

In fact the normalized counts have distinct exponential rates,
$$
 \lim_{n\to\infty}(A_n(123123)/n!)^{1/n}=1,
 \qquad
 \lim_{n\to\infty}(A_n(111234)/n!)^{1/n}=\frac{1+\sqrt3}{2}.
$$

For the first limit, replace the two halves by $m$ intervals of equal length and subdivide each into $L$ equal slots. Condition on the unordered pair of intervals chosen by each designated pair. For every two distinct intervals, the letters assigned to this pair separately satisfy the counting lemma, independently across interval pairs. Ignore letters with both copies in one interval. Averaging now bounds avoidance by
$$
 2^{2(L-1)^2\binom m2}
 \left(\frac1m+(1-1/m)\frac{4(2L-1)}{L^2}\right)^r.
$$
The base can be made arbitrarily small by taking fixed large $m,L$. For any fixed $0<z<1$, choose this base $b$ small enough that $z+b(e^z-1-z)\le1$. The composition induction above bounds the normalized count by a constant times $z^{-n}$. Letting $z$ increase to 1 and counting permutations for the lower bound gives the result.

For the second limit, now designate three copies of each of the $r'$ labels occurring at least three times. List their latest designated positions in increasing order of label. These independent identically distributed continuous random variables have a uniform relative order. A strictly increasing subsequence of four yields $111234$, using the three designated copies of the first label and the latest designated copy of each other label. A permutation avoiding such a subsequence is determined by coloring each position by the length (at most three) of its longest increasing subsequence ending there, and recording the color of each value as well. Within a color, the values must decrease. Hence avoidance has probability at most $9^{r'}/r'!\le e^{9/b} b^{r'}$ for every fixed $b>0$. For $0<z<\sqrt3-1$, we may choose $b$ small enough that
$$
 z+z^2/2+b(e^z-1-z-z^2/2)\le1.
$$
The same composition induction bounds the normalized count by $e^{9/b}z^{-n}$. For the lower bound the earlier recurrence gives $D_n\ge\lambda^{n-1}$ with $\lambda=(1+\sqrt3)/2$, since $\lambda^2=\lambda+1/2$. Letting $z$ increase to $1/\lambda$ proves the second limit.

**Source of the strict question.** Cliff Packman, [Wilf invariants of Cayley permutations](https://zenodo.org/records/25477663/files/Wilf_invariants_JCMCC_R1_updated.pdf#page=13), revised manuscript p. 13, explicitly asks this strict-maximum version of [Cerbai et al., Conjecture 8.8](https://ajc.maths.uq.edu.au/download/94/ajc_v94_p267.pdf#page=30). The answer is negative.
