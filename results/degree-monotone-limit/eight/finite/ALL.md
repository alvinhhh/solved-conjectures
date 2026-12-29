# All 718 classes for paths of order eight

For [Žarko Ranđelović's Problem 15](https://arxiv.org/pdf/2612.26514#page=12), write \(h(n,8)\) for the minimum size of a simple graph of order \(n\) with no simple nondecreasing degree path on eight vertices, but with such a path after inserting any missing edge and recomputing the degrees.

**Theorem.** For every \(n\ge364\), put
\[
 C=\left\lceil\frac{1025n}{718}\right\rceil,\qquad
 a=718C-1025n,\qquad
 (c_0,c_1,c_2,c_3,c_4)=(0,136,252,168,84).
\]
Then
\[
 \boxed{\displaystyle h(n,8)=C+\mathbf1_{\{a<c_{a\bmod5}\}}.}
\]
The correction is zero on 592 residue classes and one on 126. In particular \(h(n+718,8)=h(n,8)+1025\) on this range. We make no claim that 364 is the best starting order.

The [cutoff](CUTOFF.md) gives the two adjacent bounds. [Star blocks](STARS.md) attain the lower bound for \(a\ge c_{a\bmod5}\). For the converse, the largest integer \(a\) left to consider is 247. We show that any saturated graph with \(n\ge364\) and \(D=718e-1025n\le247\) satisfies \(D\ge c_{D\bmod5}\).

## The structural inputs

We use the [order-eight argument](../PROOF.md) and [finite reductions](PROOF.md), including the low-degree lemmas of Akbar Davoodi cited there. The [upper degree lemma](APEX.md), [cubic reduction](CUBIC.md) and [degree-four classification](CLUSTERS.md) apply in that order under \(12D\le2964\). Here are the precise facts needed. Paths have order equal to the number of vertices. The suffix order of a vertex is the maximum order of a nondecreasing degree path starting there. A peak has no neighbor of higher degree.

* The degrees are two through five. All degree-five vertices are terminal. Every cubic has a unique high neighbor, of degree four. The components on cubics are rows, singletons with two low neighbors (\(Z\)), pairs with one low per endpoint (\(Y\)), and possibly one path of three cubics with one low per end. A low means a vertex of degree two. Outside rows all lows are isolated in the low subgraph. Write \(T=0\) or 1 for the number of exceptional paths.
* Let \(A,J\) count the degree-four peaks without high neighbors and those paired with another peak as each other's only high neighbor. Their suffix orders are one and two. All row positions go to these peaks. Each \(A\) uses at least two row ends and each \(J\) at least two row interiors. With \(R\) rows put \(b=R-A\) and \(v=R-J\), both nonnegative.
* The degree-four nonpeaks form \(M\) ordinary pairs, \(S\) three-arm stars and possibly one further pair carrying a triangle. Each such vertex has exactly one adjacent five. An end peak has a single high neighbor, a nonpeak. Apart from the two peaks in a possible triangle all remaining degree-four peaks are end peaks. Count the triangle group separately, including its end peaks. There are \(4M-h\) end peaks at ordinary pairs. From now on “pair” in the counts refers only to these ordinary pairs. The \(h\) remaining direct positions on the paired nonpeaks are \(Z\) or \(Y\). The paired nonpeaks have suffix order three and their end peaks four. At the latter peaks there are \(3M+F\) positions receiving a lower input of order three, \(F\ge0\). Such inputs are from \(Y\) or the middle of the exceptional path. Here and below an input order means the maximum order ending at the lower neighbor.
* The stars have \(3S+P\) end peaks with \(0\le P\le3S\). Their \(3S-P\) remaining arm positions are \(Z\). The arms have suffix order four, and their end peaks five. The latter receive only \(Z\) or direct lows.
* Each triangle group has two nonpeaks, two triangle peaks and two end peaks. Its ten lower positions all carry \(Z\), at peaks of suffix order five. Write \(K\in\{0,1\}\) for the number of such groups.

An isolated low always meets a cubic. In fact on raising the low alone, the new path requires a step from a cubic. There are at most four predecessors through such a cubic, since no row cubic meets an isolated low. Thus a direct high neighbor of the low needs suffix order at least three. The only available positions are at end peaks. Write \(D_p,D_s\) for the numbers of direct lows at end peaks of pairs and stars. In particular the fives have only nonpeak neighbors. If the opposite cubic is \(Z\) the direct high vertex needs suffix order at least five, as at most two vertices precede the raised low via \(Z\).

The exceptional path ends have inputs of order four, since the two lows are distinct by the cubic reduction. Its middle has order three. The ends cannot go to an end peak of a pair, by the suffix order, or directly to a nonpeak by the lists above. Thus \(q\) of its cubics go to end peaks of pairs, \(0\le q\le T\), and the remaining \(3T-q\) go to \(A,J\).

## Positions and low incidences

Let \(y\) count the \(Y\) vertices at \(A,J\), and \(w\) the ones directly on paired nonpeaks. Put \(u=y+w\). The total number \(Y_*\) of \(Y\) vertices and the number \(Q\) of \(Z\) vertices with high neighbor of suffix order at most three are
\[
 \begin{aligned}
 Y_*&=3M+F-q+u,\\
 Q&=(3J-4b-3T+q-y)+(h-w).
 \end{aligned}                                                        \tag{1}
\]
Indeed \(4A+3J-4R=3J-4b\) positions at \(A,J\) remain after the rows. The other \(Z\) vertices are on end peaks of pairs, on stars or in a triangle group. Their inclusion gives
\[
       Z_*=Q+9M-3h-F-D_p+12S+2P-D_s+10K .                             \tag{2}
\]
The term \(F\) accounts for all further three-inputs, including any exceptional one.

For each of the \(2Q\) low incidences look at the other side of that low. It must be among the following positions.

1. A low incidence of a \(Y\) vertex or of the exceptional path.
2. A low incidence of a \(Z\) on a star arm. Indeed, with two \(Z\)'s only the opposite side could have suffix order at least four at its high neighbor. This high neighbor must be a nonpeak by the unique-candidate insertion of the order-eight argument.
3. A direct low incidence at a star end peak, by the order-five requirement.

These opposite incidences are distinct. Therefore the integer
\[
           d=Y_*+2(3S-P)+D_s+2T-2Q
\]
is nonnegative. Moreover
\[
                            u\le d+2h .                          \tag{3}
\]
To see this, take a \(Y\) at \(A,J\). If its low is not used in the list of opposite incidences it is counted in \(d\). If it is used opposite a \(Z\) directly on a paired nonpeak there are at most \(2(h-w)\) such incidences. Otherwise it is opposite a \(Z\) at \(A,J\). Neither of the two high neighbors through these \(Y,Z\) positions then has sufficient suffix order, so the high neighbor of the cubic partner of the \(Y\) must be the sole candidate. It must be a nonpeak by the same insertion test. Hence this partner is among the \(w\) direct \(Y\)'s, and distinct vertices have distinct partners. This proves \(y\le d+2(h-w)+w\), giving (3).

## The two congruences and parity

Counting all degrees now gives
\[
\begin{aligned}
 n_2&=2R+Z_*+(Y_*+2T+D_p+D_s)/2,\\
 n_3&=4R+Z_*+Y_*+3T,\\
 n_4&=R-b+J+6M-h+7S+P+6K,\\
 n_5&=(2M+4S+2K)/5 .
\end{aligned}                                                        \tag{4}
\]
From (1), (4) and the expression for \(d\),
\[
 d\equiv F-2P+D_s+8(b+T)-2h\pmod3,\qquad
 d\equiv D_p\pmod2,\qquad D_p+D_s\equiv0\pmod2 .                   \tag{5}
\]
The last condition uses that \(Y_*\) counts both endpoints of each cubic pair. The first two conditions alone would allow a spurious offset of 162.

Substitute (4) into \(D=-307n_2+52n_3+411n_4+770n_5\). This gives the identity
\[
\begin{aligned}
12D&=60v+12B,\\
12B&=1724b+1784T+2584h+2688K+1008S+208P+1144F+252q\\
   &\qquad{}+1218D_p+520D_s+698d-252u .
\end{aligned}                                                        \tag{6}
\]
The combined contribution of \(h,d,u\) is at least \(2080h+446d\) by (3). Thus \(b,T,h,K\le1\), \(S,F,D_p\le2\), \(D_s\le5\), \(d\le6\), with all parameters nonnegative integers. Also \(D_s=0\) if \(S=0\).

If \(K=1\), only 276 units remain. This forces \(b=T=h=S=F=D_p=D_s=d=0\), and hence \(q=P=u=0\), giving \(B=224\). For \(K=0\) the following table is obtained by substituting these ranges in (6), retaining (5), \(P\le3S,\ q\le T,\ u\le d+2h\) and \(12B\le2964\). It includes all rows with any surviving value. No realizability of the listed parameters is required.

| \((S,T,h,b)\) | \(B\) |
|---|---|
| \((0,0,0,0)\) | 0, 203, 223, 244 |
| \((1,0,0,0)\) | 84, 136, 188, 193, 214, 235, 245 |
| \((2,0,0,0)\) | 168, 220 |
| \((0,1,0,0)\) | 223, 244 |
| \((0,0,0,1)\) | 218, 239 |
| \((1,0,0,1)\) | 245 |

The value 224 and every table entry satisfy \(B\ge c_{B\bmod5}\). Since \(D=B+5v\), this proves the converse, hence the theorem.

Run [the exact arithmetic check](residue247.py) with `python3 -IBO residue247.py`. It compares the affine identity on a basis, reproduces the full table, removes the direct-low parity condition as a control, and checks the period and totals. The graph classification is proved separately in the linked lemmas.
