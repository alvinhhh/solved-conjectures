# Counting through excess 135

Use the notation of [the order-eight argument](../PROOF.md). We consider graphs saturated for simple paths of eight vertices of nondecreasing degree, with the degrees recalculated after a missing edge is inserted. Write \(D=718e-1025n\).

**Theorem.** If \(n\ge364\) and \(D\le135\), then
\[
       (n,e)=(718m+7v-26S,\ 1025m+10v-37S)
       \quad(m,v\in\mathbb Z,\ m\ge1,\ v\ge0,\ S\in\{0,1\}).
\]
In particular \(D=5v+84S\). Both offsets are realized by the [explicit blocks](STARS.md). This restriction on \(D\) is sharp at the next integer, since a block of excess 136 on 334 vertices can be padded by blocks of excess zero.

For \(n\ge364\) put \(C=\lceil1025n/718\rceil\) and \(a=718C-1025n\). When \(a\le135\), the answer is \(C\) if \(5\mid a\) or \(5\mid a-84\) with \(a\ge84\), and \(C+1\) otherwise. Indeed, the positive cases follow from [the block construction](STARS.md) and the negative cases from this theorem and the [cutoff](CUTOFF.md). This adds 30 strict classes to the 67 from [near equality](NEAR.md). With 592 classes attaining \(C\), this gives 689 of the 718 classes.

## Local consequences

Apply the [lower reduction](LOWER.md) and the [nonpeak lemma](NONPEAK.md). We use their allowances in units of \(12D\le1620\). Each saving below a stated allowance increases the combined residual by the same amount. In particular a pair or star is summed together with all its attached end peaks, including any surplus at those peaks. Internal transfers cancel. All lower charges below use the assignment in the order-eight argument.

Write \(A\) for a degree-four peak without high neighbors and \(J\) for a degree-four peak matched to another such peak. Use the same symbols for the counts. Every other degree-four peak is an end peak attached to a nonpeak. There are \(R\) rows. As proved in the nonpeak lemma, each \(A\) requires two row ends and each \(J\) two row interiors. Each remaining position at either type may be charged 431. Every further row end refunds 431 instead, saving 862. There are \(2(R-A)\) further ends, since ends can only go to \(A\). Thus \(A=R\), and \(v=R-J\ge0\). After removing the \(4R\) row incidences, exactly \(3J\) lower positions remain at \(A,J\).

**The pair of cost 1188.** Such a pair would be unique and could not coexist with a star or another pair of positive minimum cost. Its one direct lower position at a nonpeak \(w\) must be occupied by a \(Z\), a cubic singleton with two low neighbors. This is the only direct lower position at any nonpeak, and \(s(w)=3\). We show that each of these two low incidences charges at most \(215.5+349\) at \(w\).

* Opposite another \(Z\), the high vertex \(w\) is ineligible since its suffix has order less than four. A direct high opposite, or a cubic outside \(Z,Y\), also costs at most 215.5 at \(w\).
* Opposite a \(Y\) (one of two adjacent cubics, each with one low), the two high neighbors of this cubic pair cannot both lie at \(A,J\). Both positions would then be uncharged, saving \(2\cdot431\) in addition to 1188. Thus at least one is an end peak of suffix order four. It and \(w\) are distinct candidates, so at most 349 of the shared charge reaches \(w\).

The allowance 1827 at \(w\) is therefore reduced to at most 1129. This leaves at least \(1188+698>1620\), impossible. Every remaining nonpeak pair has four end peaks with at least three supplying. We denote an end peak of a pair by \(H\), so \(s(H)=4\).

**Other cubic components.** A singleton with just one low retains 334.5. Its two high positions are uncharged. Neither is a supplying input, since its order is two. Both must therefore be at \(A,J\), as any other available position would lose at least 1827. The total is already \(334.5+862=1196.5\). There is no star or other exceptional cubic component. The singleton reserved 913.5 for its low. Opposite \(Y\) the whole reserve is unused. Opposite a high vertex at most 609 is needed, and an additional uncharged position at \(A,J\) saves 431, or a direct low at \(H\) saves at least \(1827-609\). Opposite \(Z\) the reserve pays that incidence, leaving the high position of the \(Z\) charged at most 215.5 at \(A,J\), or 913.5 at \(H\). The first alternative needs a further observation. With both high neighbors of the singleton and the high neighbor of \(Z\) at \(A,J\), raising their common low gives at most two vertices before it, and at most one cubic followed by two high vertices after it. It cannot be ready. Thus every possibility is excluded.

A path of three cubics retains 60 and its three high positions save at least \(3\cdot431\), leaving at most 267 units in the graph. Again no star or other exceptional component can occur. Each end has reserved 913.5 for its low. Opposite anything except \(Z\) at least \(913.5-609\) is unused, including the case of a low common to both ends. Opposite \(Z\) each such incidence reduces the allowance at the high neighbor of the \(Z\) by at least 215.5. Indeed the two low incidences are allowed 215.5 each at \(A,J\), and 913.5 each at \(H\), with no charge on a covered incidence. This adds even for two incidences on the same \(Z\), and \(2\cdot215.5>267\).

No isolated low can be adjacent directly to \(A,J\). Its other neighbor is now \(Y\) or \(Z\), requiring a suffix of order at least four at the direct high neighbor. A direct low at \(H\) can only be opposite \(Y\), since \(Z\) would require order five.

## A count of unused incidences

Let \(M\) count nonpeak pairs and \(S\) count stars. We have \(S\le1\). There are \(3S+P\) end peaks on stars, where \(0\le P\le2S\). The arms together receive \(3S-P\) direct \(Z\)'s. A star end peak has suffix order five and cannot receive \(Y\). It receives only \(Z\)'s and possibly a direct low. Let \(D_p,D_s\) count direct lows at end peaks of pairs and stars respectively.

Let \(y\) count \(Y\)'s at \(A,J\). Every supplying position at \(H\) must use \(Y\), so write \(3M+F\) for the number of \(Y\)'s at \(H\), with \(F\ge0\). The total numbers of \(Y,Z\) vertices are
\[
 \begin{aligned}
 Y_*&=3M+F+y,\\
 Z_*&=(3J-y)+(9M-F-D_p)+(12S+2P-D_s).
 \end{aligned}
\]
The last summand counts \(3S-P\) direct arm positions and \(3(3S+P)-D_s\) positions at the end peaks of stars. As the remaining low incidences are paired, the degree counts are
\[
 \begin{aligned}
 n_2&=2R+Z_*+(Y_*+D_p+D_s)/2,& n_3&=4R+Z_*+Y_*,\\
 n_4&=R+J+6M+7S+P,& n_5&=(2M+4S)/5.
 \end{aligned}                                                    \tag{1}
\]

There are \(3J-y\) vertices \(Z\) at \(A,J\). Consider the opposite side of each of their \(2(3J-y)\) low incidences. Only the following can occur.

1. A \(Y\) at \(H\) whose cubic partner is at a distinct \(H\). Indeed the \(Z\) side is ineligible. The only possible candidates are the two highs of the cubic pair, and one candidate alone cannot be a peak.
2. A direct \(Z\) at a star arm. Among possible opposite \(Z\)'s only a nonpeak of suffix order at least four can be the sole candidate.
3. A direct low incidence at a star end peak, by the suffix requirement of five.

Passing to the opposite incidence at a low is an involution and hence injective, including at a cubic with two such incidences. Thus the number
\[
 d=Y_*+2(3S-P)+D_s-2(3J-y)
   =3M+F+6S-2P+D_s+3y-6J
\]
counts unused opposite incidences among all \(Y\)'s, the indicated arm incidences and the direct lows at star end peaks. In particular \(d\ge y\), and
\[
              d\equiv D_p\pmod 2,\qquad d\equiv F-2P+D_s\pmod 3.     \tag{2}
\]
The first congruence uses the integrality of \(n_2\).

Using \(D=-307n_2+52n_3+411n_4+770n_5\), equation (1) gives exactly
\[
  12D=60v+1008S+208P+1144F-252y+520D_s+1218D_p+698d.                \tag{3}
\]
In particular the last term together with the negative one contributes at least \(446d\). If \(d\) is odd, its contribution with \(D_p\) is at least \(446+1218=1664\). Hence \(d\) is even and \(d\le2\). For \(d=2\), (3) forces \(S=F=0\), whence \(P=D_s=0\), contradicting (2). Thus \(d=y=0\) and \(D_p=0\) as a positive even value is too expensive.

If \(S=0\), (2) now forces \(3\mid F\), and (3) gives \(F=0\). If \(S=1\), again \(F=0\), and \(208P+520D_s\le612\) leaves only \((P,D_s)=(0,0),(1,0),(2,0),(0,1)\). Only \((0,0)\) passes (2).

Consequently \(M=2J-2S\) and \(n_5=4J/5\). Since \(J\) is even and degree five occurs, write \(J=10m\) with \(m\ge1\). Equation (1) becomes
\[
    (n_2,n_3,n_4,n_5)=(260m+2v-9S,\ 310m+4v-12S,\ 140m+v-5S,\ 8m).
\]
Summing and taking half the degree sum proves the theorem.

The [numerical check](count135.py) verifies the linear identity, the parameter bounds, the normal forms and the residue count. The local structural implications are proved separately in [LOWER](LOWER.md) and [NONPEAK](NONPEAK.md).
