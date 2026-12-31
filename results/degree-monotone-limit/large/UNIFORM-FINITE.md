# The limit at every remaining order

For \(k\ge14\) put \(D=k-4,\ q=k-1\), and
\[
 X=\begin{cases}
 3\cdot2^{a-1}&D=2a,\\
 2^{a+1}& D=2a+1.
 \end{cases}
 \qquad \rho_k=\frac{60X-25}{41X-12}.
\]
For the saturation number in [Ranđelović, Problem 15](https://arxiv.org/pdf/2612.26514#page=12) we have
\[
 \lim_{n\to\infty}\frac{h(n,k)}n=\rho_k,\qquad
 h(n,k)\ge\lceil \rho_k n\rceil\quad(n\ge69).
\]
Moreover, for every positive \(n\),
\[
 h(n,k)=\rho_k n\quad\Longleftrightarrow\quad
 n=\frac{u(41X-12)}5,\qquad u\ge2,\quad 5\mid u(X-2)
\]
for an integer \(u\). This describes all exact equality sizes. We make no claim here that 69 is the best cutoff or that the ceiling is always attained.

## Proof of the bound

In the ready case combine the [uniform accounts](UNIFORM.md), [block analysis](UNIFORM-BLOCKS.md) and [tree estimate](UNIFORM-TREES.md). The accounts first cover all low and cubic costs by bills on higher vertices, allowing refunds. Charges at vertices of degree at least five are funded, with specified receipts for adjacent fours. An isolated four or pair of adjacent peaks has already been settled in these accounts. For the remaining components of the fours, the block analysis handles each component containing a cycle, reducing the sole terminal exception to the tree estimate. Every remaining tree is covered by that estimate. Summing the original weights gives
\[
            (41-12/X)e-(60-25/X)n\ge0 .
\]
Here is why this argument applies to arbitrary saturated graphs in the required range.
Take \(n\ge69\). For \(n<k\) only the complete graph qualifies, giving strict inequality. Otherwise let \(p\) count peaks of degree at least four. If the maximum degree is at most three or \(p\le2\), apply [the small-peak bound](ELEVEN-FINITE.md) to obtain
\[
                e/n\ge 3/2-5/(2n)>60/41>\rho_k.
\]
For maximum degree four and \(p\ge3\), [the stronger bound](TWELVE-FINITE.md) gives \(e/n\ge116/79>60/41\).

In the remaining case \(p\ge3\) and the maximum degree is at least five. Use the readiness criteria of [the finite reduction](TEN-FINITE.md) as in [the proof at order thirteen](THIRTEEN-FINITE.md). There are no isolates or leaves, and all lows, cubic peaks, cubics with a unique higher neighbor and degree-four peaks are ready since each misses a strictly higher peak. These are precisely the readiness assumptions used for the low and cubic descriptions and bills. The nonadjacent peak and unique-higher avoidance tests follow from insertion. In the block and tree proofs only the indicated degree-four peaks require witnesses. A prefix at a nonpeak ending there after a strict lower input need not be a witness.

For clarity, the only two extra checks in funding the higher degrees concern a four requiring a payment of \(14.6\) and a five sending a shortfall to a sole equal neighbor. An increased payment at a four with one high neighbor requires a direct \(J\) from a low with a \(Z\) on its other side. The four's higher neighbor cannot be a peak. Indeed insert from the low to this alleged peak. The raised peak can occur only last, and a new path must use the raised low. At most two vertices can precede it, followed after the low by at most the four and the terminal peak. This is impossible. Following strict increases from its sole high neighbor reaches a peak strictly above that neighbor. Thus the four misses a higher peak, is ready, and its sole high neighbor is a five with both an equal and a higher neighbor by the uniform accounts. In particular this payment is impossible at a five with only one neighbor of degree at least five. A shortfall at such a five in turn requires a direct \(J\), and the identical insertion excludes a peak at a sole equal recipient. These are all the additional requirements.
The matching upper estimate follows from [the tree construction](PROOF.md) and [its padding bound](LINEAR.md), which gives \(h(n,k)\le \rho_k n+40(k-1)\) for \(n\ge15(k-2)\). This establishes the limit without a readiness hypothesis.

## Equality

First, if \(\rho_k n\) is an integer with \(n>0\), then \(n\ge69\). Indeed the common divisor of numerator and denominator divides
\[
                60(41X-12)-41(60X-25)=305 .
\]
For \(X\ge512\), \(41X-12>68(305)\). Below 512 the possible values are \(48,64,96,128,192,256,384\), none congruent to 36 modulo 61. Thus \(41X-12\) is not divisible by 61, the common divisor is at most five, and the conclusion follows in this case as well.

Equality in the bound requires equality throughout the accounts. No whole cubic component, row or ordinary cubic path can occur, by their strict surplus. No degree can exceed five. Hence every five is a peak. There is no increased payment to a four or shortfall transfer between fives. A five with one equal neighbor has no direct \(J\) by the insertion argument, with the other costs each at most \(H\), and retains strict slack. One with at least two equal neighbors spends at most \(3(12.2)<5H\). Thus each five is isolated among the fives. It must pay \(H\) to each of five fours, since every other bill at such a five is strictly smaller.

An isolated nonpeak four likewise has strict slack. With just one higher neighbor and \(g=q-1\) the cost is at most \(2B-0.8<W\). With smaller prefix order there can be no direct \(J\), since its higher neighbor is a terminal five, so even \(3(6.875)<W\) suffices. With at least two higher neighbors the estimates in the uniform accounts were strict. All other isolated fours and isolated pairs of peaks have already been strictly excluded.
The block and tree estimates now force full trees of diameter \(D\). Each internal vertex has one neighbor of degree five. Each leaf has three \(Z\)'s, since no other lower input costs \(C\). This exhausts all the fours and fives, leaving only \(Z\)'s as cubics since every remaining cubic has a high neighbor. Every low therefore lies between two \(Z\)'s. In particular the number \(u\) of trees is positive. Counting degree classes gives
\[
        (n_2,n_3,n_4,n_5)
        =u\left(3X,3X,2X-2,\frac{X-2}{5}\right),
        \qquad n=\frac{u(41X-12)}5.
\]
These forced incidences put the graph in the tree and support class of the equality construction. By [the one-tree exclusion and ring construction](RINGS.md), one tree is impossible, and for every \(u\ge2\) with \(5\mid u(X-2)\) these counts are realized by a ready saturated graph. Its size is \(u(60X-25)/5\). This proves both directions.
