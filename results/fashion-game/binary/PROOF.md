# Bit complexity of the fashion game with a conformist

## Setting and scope

Yuki Goto and Yoshio Sano, [*The fashion game on complete multipartite graphs*, §4, p. 11](https://arxiv.org/pdf/2612.25267v1#page=11), ask about nonpositive utility and computational complexity. Their [Proposition 3.9](https://arxiv.org/pdf/2612.25267v1#page=6) uses the number of vertices as a size parameter. The binary input considered here lists the pairs \((c_i,r_i)\) of conformist and rebel counts, with \(s_i=c_i+r_i>0\), \(1\le i\le m\), \(m\ge3\), and at least one conformist. Write \(n=\sum_i s_i\) and \(d_i=n-s_i\). The action bound \(k\ge2\) and threshold are also binary when variable. The choices of vertices in one part are summarized by counts of each type in each color. A conformist with \(b\) matching neighbors gets \(2b-d_i\), a rebel gets \(d_i-2b\), and \(u_k\) is the largest attainable minimum payoff.

The decision problem asks if integer counts exist that meet the threshold, allowing the color totals to be chosen. **For every fixed \(k\ge2\), the problem is weakly NP-complete at each fixed \(t\ge-1\). Every instance admits \(t\le-2\).** Even under the promise \(u_k\le0\), each pair of possible utility values is NP-hard to distinguish. Theorem 4 separates prescribing the color totals from fixing the type permissions in each cell.

For the unrestricted upper bounds we use the preceding three-color compression theorem and interval test (Theorems 1 and 2 of [Three actions suffice in the presence of a conformist](../PROOF.md)). The hardness reductions below are independent of those results.

## Theorem 1. Positive thresholds on binary input

For each fixed integer \(T\ge1\) and each fixed \(k\ge2\), deciding \(u_k\ge T\) is weakly NP-complete. This holds for equal-sized parts, each containing both types. In fact, on the constructed instances, simultaneously for every \(k\ge2\),
\[
 u_k=
 \begin{cases}
 T &\text{on a yes-instance},\\
 0 &\text{on a no-instance if }T\text{ is even},\\
 -1 &\text{on a no-instance if }T\text{ is odd}.
 \end{cases}
\]
Thus even distinguishing \(0\) from \(2\) is NP-hard. The unrestricted problem with a conformist and variable \(k,T\) is weakly NP-complete as well.

### Two colors on parts containing conformists

The positive-threshold reduction to signs is [Goto–Sano, Theorems 2.6 and 3.1 and Lemma 2.4](https://arxiv.org/pdf/2612.25267v1#page=3). For completeness, suppose \(c_i>0\) in every part and the threshold \(t\) is positive. Each part's conformists use just one color since it needs a strict majority outside the part. Three distinct such colors in parts \(i,j,\ell\) would use more than \((d_i+d_j+d_\ell)/2\ge n\) vertices. The same argument applies at threshold zero when all degrees are odd. Keep the conformists' colors, using two colors in total, adjoining a second if necessary. No rebel in a part could have used that part's conformist color. Give all its rebels the opposite color. The outside support for each conformist weakly increases, and each local rebel now has the same payoff as that conformist. Thus two colors suffice at these thresholds.

Let \(p_i=c_i-r_i\), let \(\varepsilon_i=1\) when part \(i\)'s conformists use the first color and \(-1\) otherwise, and orient the colors so that the global first-minus-second difference \(D=\sum_i\varepsilon_i p_i\) is nonnegative. The common payoff in part \(i\) is
\[
 \varepsilon_i D-p_i. \tag{1}
\]

### Reduction

We reduce from [PARTITION, MIT 6.046J Lecture 16](https://ocw.mit.edu/courses/6-046j-design-and-analysis-of-algorithms-spring-2015/f2829e57caade7e7f21d765b8e7b9058_MIT6_046JS15_lec16.pdf#page=7), which asks whether a nonempty list of positive integers \(a_1,\ldots,a_h\) of sum \(W\) has a subset of sum \(W/2\). Set
\[
 D_0=2T(W+1),\qquad B=D_0+T.
\]
Use \(2h+4\) parts with differences \(p_i\) given by
\[
 D_0-T,\quad T,\quad
 \underbrace{-B,\ldots,-B}_{h+2},\quad
 -(B+2Ta_1),\ldots,-(B+2Ta_h).
\]
All have the parity of \(T\). Use common size \(s=B+2T\max a_i+2\), setting \(c_i=(s+p_i)/2\) and \(r_i=(s-p_i)/2\). Both are positive. The output length is polynomial in the binary input length. Alternatively, taking \(s_i=|p_i|+2\) gives exactly one minority player per part if equal sizes are not required. The parity and all the arguments below are unchanged.

At any positive threshold both positive \(p_i\) require \(\varepsilon_i=1\), so \(D>D_0-T\). For a negative \(p_i=-b_i\), call the part selected if \(\varepsilon_i=-1\), contributing \(+b_i\) to \(D\). At least one of the \(h+2\) copies of \(-B\) must be selected. Otherwise
\[
 D\le D_0-2B+2TW < D_0-T.
\]
Such a selected copy forces \(D<B=D_0+T\). As the number of negative parts is even, \(D-D_0\) is divisible by \(2T\), hence \(D=D_0\). If \(j\) negative parts are selected, with item weights of sum \(A\) among them, then
\[
 0=D-D_0=2(j-h-1)B+2T(2A-W).
\]
Since \(B>TW\), necessarily \(j=h+1\) and \(2A=W\). Moreover the first part has payoff exactly \(T\).

Conversely any half-sum subset can be padded to \(h+1\) selected parts using copies of \(-B\). This gives \(D=D_0\) and every payoff in (1) is at least \(T\). On no-instances with even \(T\), splitting each part equally gives zero. With odd \(T\), each degree is odd since the number of odd-sized parts is even. Every payoff is odd, so a feasible zero threshold would give positive payoffs, which was excluded. Splitting each part with discrepancy one, half in each orientation, gives at least \(-1\). This proves the claimed values.

For membership in NP one may give two or three columns of binary type counts by the preceding compression theorem, with the elementary balanced construction for thresholds at most \(-2\). All sums and payoff checks have polynomial bit cost. The preceding interval test is pseudopolynomial in \(n\) even when \(k\) varies. This proves the complexity assertions.

### A sparse conformist variant for variable threshold

If the positive threshold is an input, one conformist per part suffices for hardness for every fixed \(k\ge2\). For \(k=2\), even one conformist in the entire graph suffices. Both versions allow nearly equal sizes.

Set \(m=2h+2,\ B=4m(W+1)\). Use \(h+2\) entries \(b_i=B\) and the \(h\) entries \(B+2a_i\). Set \(p_i=-b_i\) and ask for threshold \(B\). Take \(c_i=1,r_i=b_i+1\) in each part. For the second version keep just one such part and set \(c_i=0,r_i=b_i\) in the others. The size ratio is at most \(1+(2W+2)/B<1+1/m\).

In the second version (1) still applies because with two colors and positive threshold every part's outside difference has a strict sign, which determines the action of every player in the part. This is [Goto–Sano, Proposition 3.5](https://arxiv.org/pdf/2612.25267v1#page=5). In either version some entry \(B\) must contribute \(+B\) to \(D\), since otherwise \(D\le-2B+2W<0\). Its payoff is \(B-D\), forcing \(D=0\). A zero signed sum of the \(b_i\)'s requires equally many signs of each kind since \(B>W\), and then exactly a partition of the weights. Conversely a partition padded with constant entries to equal cardinalities gives \(D=0\) and all payoffs at least \(B\).

## Theorem 2. Zero under the nonpositive promise

For every \(k\ge2\), distinguishing \(u_k=0\) from \(u_k=-1\) is NP-hard on binary instances with both types in every part, even when all but one part have just one conformist. The reduction has the same answer simultaneously for all \(k\ge2\). Thus the threshold zero problem is weakly NP-complete, with hardness already under the indicated promise.

Given the same weights, put \(L=2W+1\). Make \(2h\) ordinary parts with odd parameters
\[
 b_1,\ldots,b_{2h}=L+2a_1,\ldots,L+2a_h,\ \underbrace{L,\ldots,L}_{h}.
\]
Use \(c_i=1,r_i=1+b_i\), so \(p_i=-b_i\). A signed zero sum of the \(b_i\)'s is equivalent to PARTITION. Indeed the signed count is even, and a nonzero count would contribute at least \(2L>2W\) in absolute value from the constant terms alone. Zero signed count means exactly \(h\) positive signs. A half-sum subset can always be padded with unweighted copies of \(L\) to meet this condition.

Write \(N=\sum_{i=1}^{2h} s_i\), which is even. Add one large part of even size \(M=N+4\), with \(M-1\) conformists and one rebel. At threshold zero, suppose all its conformists use the same color \(A\). Each ordinary conformist must also use \(A\), since any other color has at most \(1+N-s_i<(M+N-s_i)/2\) neighbors outside its part. Every ordinary degree is odd, so an ordinary rebel cannot use its part's conformist color. Thus at most \(2h<N/2\) outside vertices support the large part's conformists, a contradiction. In particular a positive threshold is impossible.

Two different conformist colors in the large part require exactly \(N/2\) ordinary vertices of each, leaving no other color on the ordinary vertices. The exceptional rebel in the large part may use a third color. Each ordinary conformist has a strict majority outside its part by degree parity, so its rebels all use the opposite of these two colors. Equality of the two totals is precisely a signed zero sum of the \(b_i\)'s. Conversely use any such signed sum to orient the ordinary parts, and split the large part equally. Its payoffs are zero and every ordinary payoff is \(b_i\) by (1) at \(D=0\). Even without a partition, the ordinary parts can be split with discrepancy one, half in each direction. Splitting the large part equally then gives minimum at least \(-1\). All counts have polynomial bit length.

## Theorem 3. The last nontrivial threshold

For every \(k\ge2\), both of the following distinctions are NP-hard, even with exactly one player of the minority type in each part. The reductions work simultaneously for all \(k\).

* With all sizes odd and \(m\) odd, distinguish \(u_k=0\) from \(u_k=-2\).
* With exactly two sizes even and \(m\) odd, distinguish \(u_k=-1\) from \(u_k=-2\).

Thus threshold \(-1\) is weakly NP-complete, with hardness even under the strictly negative promise.

The extra issue is that in a two-color solution a part of even degree may have equal outside support for both colors, allowing arbitrary local assignments. The construction forces a prescribed global color difference despite these choices.

### The two-color rule

Let \(D\) be the nonnegative global difference and let \(\delta_i\) denote the first-minus-second count in part \(i\). Both constructions have \(n\) odd, so \(D\) is positive and odd. The outside difference is \(D-\delta_i\). At threshold \(-1\), an odd-sized part has even degree and must reach zero. In such a part, if the outside difference is positive the part must have \(\delta_i=p_i\), and if negative it must have \(\delta_i=-p_i\). At equality any local assignment with \(\delta_i=D\) works. This yields two local rules.

* A part with \(p_i=p>0\) and one rebel can contribute \(p\) when \(D\ge p\), or \(D\) when \(D\le p+2\).
* A part with \(p_i=-b\), \(b>0\), can contribute \(-b\) always, \(+b\) when \(D\le b\), or \(D\) when \(D\le s_i\).

In an even-sized part, \(D-\delta_i\) is odd. If its magnitude is one, any local assignment with that difference works at threshold \(-1\). At larger magnitudes the same sign rule forces \(\delta_i=p_i\) or \(-p_i\) as above. These local possibilities suffice subject to \(\sum_i\delta_i=D\), since the outside differences then have the stated values.

### Parameters

Given weights \(a_1,\ldots,a_h\) of sum \(W\), let \(Q\) be the least power of two greater than \(4h+8\). Put
\[
 L=3\cdot5\cdot7\cdots(2Q-1),\qquad
 d=1+2QL(W+2),\qquad C=L+1,\qquad
 P_-=d-Q-2,\quad P_+=d+Q .
\]
Here \(d\) is the intended global difference, distinct from the degrees \(d_i\). The odd integer \(L\) exceeds \(4Q^2\) (already its last three factors suffice for \(Q\ge16\)) and is divisible by every odd integer between \(3\) and \(2Q-1\). Pick \(1\le z<2Q\) with \(zL\equiv1\pmod{2Q}\). Set \(K=d-1+zL\) and use the \(2h\) ordinary parameters
\[
 b_1,\ldots,b_{2h}=K+2QL a_1,\ldots,K+2QL a_h,\ \underbrace{K,\ldots,K}_{h}.
\]
They are odd multiples of \(L\), all congruent to \(1\bmod 2Q\), with \(d<b_i<2d\). As \(K>QLW\), a signed zero sum of these parameters is equivalent to PARTITION, by the same equal-cardinality argument as before.

One more parameter is
\[
 b_* = Qd+C+P_-=(Q+1)(d-1)+L .
\]
This is an odd multiple of \(L\) and exceeds \(\sum_i b_i<4hd<Qd\).

### Parts

Use the following parts. Choose \(j=0\) for the first distinction and \(j=2\) for the second.

1. For each \(b_i\) and for \(b_*\) use one conformist and \(b+1\) rebels, so the part has size \(b+2\) and \(p=-b\). Call these the negative parts.
2. For each \(p=1,C-1,P_-,P_+\) use \(p+1\) conformists and one rebel. Write \(R\) for the sum of the sizes of these four parts and the negative parts. Put \(H=2R+1\) and add \(Q-1\) parts with \(H+1\) conformists and one rebel each. In exactly \(j\) of these parts add one more conformist, changing \(p_i\) from \(H\) to \(H+1\).
3. Write \(N\) for the sum of all sizes so far. Set \(M=2N+1\). Add a final part with one conformist and \(M+1\) rebels.

There are \(Q+2h+5\) parts, an odd number, with exactly \(j\) even sizes. Their descriptions have polynomial bit length since \(Q=O(h+1)\), \(L\) has \(O(Q\log Q)\) bits, and \(z\) can be found by testing fewer than \(2Q\) residues.

### Why any feasible profile uses two colors

Call a part split if its conformists use more than one color. At threshold \(-1\), each unsplit part with \(p_i=H\) has even degree and needs at least \((n-s_i)/2+H+1=(n+H)/2>n/2\) vertices of its conformist color globally. Thus these unsplit parts have a common conformist color whenever they exist.

If at most one of the \(Q-1-j\) parts with \(p_i=H\) splits, this common color has a strict majority outside the final part. At least \(Q-4\) parts contribute an excess of at least \(H\) each over all other colors. Even if every vertex in the three remaining large parts and all \(R\) other vertices use different colors from the common one, its excess is at least
\[
 (Q-4)H-3(H+3)-R>0 .
\]
No rebel in the final part may use it. This leaves at most one supporter there, too few for any of the unsplit parts since the final part has size \(2N+3\) and all earlier parts together have size \(N\).

Thus at least two parts of even degree split. Each of these splits requires exactly half of its outside vertices in each of two colors. The two pairs coincide since the conformists in either split part lie outside the other. The two outside sets cover the graph, so no third color occurs anywhere. The split conformists get zero, proving \(u_k\le0\).

In the two-color rule the final part cannot contribute \(-M\), since \(M>N\). If it contributes \(+M\), then \(D\ge M-N=N+1>\max_{i\text{ earlier}}s_i+1\), forcing every other part to contribute its \(p_i\). Their sum is positive by the choice of \(H\), so \(D>M\), ruling out \(+M\). Thus the final part contributes \(D\), and all earlier parts must sum to zero. Necessarily \(D<H\), since otherwise just one part with \(p_i=H\) would outweigh all possible negative contributions, and every other part with \(p_i>0\) contributes nonnegatively.

Consequently each unmodified part with \(p_i=H\) contributes \(D\). Each of the \(j\) modified parts must contribute \(D\pm1\), because \(D<H\) excludes a forced assignment with \(\delta_i=\pm(H+1)\). Write \(e\) for the sum of their offsets. Thus \(e=0\) if \(j=0\), and \(e\in\{-2,0,2\}\) if \(j=2\). When \(j=2\), threshold zero is impossible. The modified parts would need a strictly positive payoff for every vertex by odd degree, forcing the excluded assignment.

### Forcing the difference

Among the \(2h+1\) negative parts let \(u\) contribute \(D\) by the equality option. Write \(\sigma_b=1\) for a contribution \(-b\), \(\sigma_b=-1\) for \(+b\), and omit the \(u\) equality terms. If \(D=1\) or \(3\), the positive parts and the \(u\) equality terms together contribute a strictly positive amount at most \(3(Q+2h+4)+2<L\). The other contributions are multiples of \(L\), impossible. Thus \(D\ge5\), and the part with \(p_i=1\) contributes one.

Among \(C-1,P_-,P_+\), the parts using the constant contribution \(p_i\) form an initial segment because the three parameters differ successively by more than two. At an overlap either allowable description may be used. According to this segment's length \(0,1,2,3\), the zero sum outside the final part takes the following form. The ranges are necessary, and may overlap.
\[
 A D+F+e=\sum_{\text{not omitted}}\sigma_b b ,
 \qquad
\begin{array}{c|c|c}
\text{range}& A& F\\ \hline
 5\le D\le C+1 &Q+2+u&1\\
 C-1\le D\le P_-+2 &Q+1+u&C\\
 P_-\le D\le P_++2 &Q+u&C+P_-\\
 P_+\le D<H &Q-1+u&C+P_-+P_+
\end{array} \tag{2}
\]
The right side is divisible by \(L\). In the first, second and fourth rows, \(F\equiv1\bmod L\). In each case \(3Q/4<A<3Q/2\) since \(0\le u\le 2h+1\). Unless \(A=Q\), the odd part of \(A\) is at least five. Indeed the only power of two in this interval is \(Q\), and the consecutive numbers of the form \(3\cdot 2^v\) bordering it are its endpoints. This odd part divides \(L\), yet would have to divide \(1+e\in\{-1,1,3\}\), impossible.

Of these three rows only the last with \(u=1\) can have \(A=Q\). Its left side exceeds \(Qd\), so \(b_*\) occurs with positive sign. Subtracting it gives
\[
 Q(D-d)+P_++e=\sum_{\text{remaining ordinary terms}}\sigma_i b_i .
\]
Since \(D,d\) are odd, the left side is congruent to \(Q+1+e\bmod 2Q\), at distance at least \(Q-3\) from zero modulo \(2Q\). The right side is congruent to an integer of absolute value at most \(2h-1<Q-3\). This is impossible.

Only the third row remains. Subtract \(b_*=Qd+C+P_-\) on both sides. Since \(d\equiv1\bmod L\), we obtain
\[
 (Q+u)(D-d)+u+e\equiv0\pmod L .
\]
The absolute value of the expression is less than \(4Q^2<L\) by \(|D-d|\le Q+2\) and \(u\le2h+1\). Thus it vanishes. As \(|u+e|<Q\), necessarily \(D=d\) and \(e=-u\).

Now the left side of (2) equals \(b_*+u(d-1)\), exceeding the sum of the ordinary parameters. Hence \(b_*\) occurs with positive sign and the remaining ordinary terms have signed sum \(u(d-1)\). Modulo \(2Q\), this forces their signed count to be zero since each ordinary parameter is \(1\bmod 2Q\), their number is less than \(2Q\) and \(2Q\mid d-1\). Their constant \(K\) terms therefore cancel, leaving absolute value at most \(2QLW<d-1\). This forces \(u=0\), so all ordinary terms occur and their signed sum is zero. This gives a partition.

Conversely a partition gives that signed zero sum. Use \(D=d\), the corresponding signed contributions on the ordinary parts, \(-b_*\) on the special part, \(\min(p_i,d)\) on all unmodified parts with \(p_i>0\), and \(d\) on the final part. If \(j=2\), give the modified parts \(d-1,d+1\). All choices are allowed since \(b_i>d\), and (2) makes their total \(d\). This gives threshold zero if \(j=0\), and \(-1\) if \(j=2\).

For either construction, splitting the even-sized parts equally and the odd-sized parts with discrepancies \(\pm1\) summing to one guarantees minimum at least \(-2\). This proves the two claimed distinctions.

## Theorem 4. Prescribed totals versus prescribed labels

In the interval criterion with \(q=2\) or \(3\) colors, supplying all column totals still leaves a weakly NP-complete decision problem for any fixed threshold \(t\ge-1\). With all cell labels supplied instead, finding feasible totals and counts is polynomial in the binary input length. More generally one can allow \(b\) rows with unspecified labels in \(4^{qb}\) times polynomial bit complexity.

**Prescribed totals.** In each of the three reductions, prescribe the two totals \((n+D)/2,(n-D)/2\), appending a zero third total when needed. Use \(D=D_0\) in Theorem 1, \(D=0\) in Theorem 2 and \(D=d\) in Theorem 3. These are valid integers. The yes constructions have these totals, while the no conclusions hold even with totals free. In the main constructions of Theorems 1–3 the two designated cells in every row are occupied in the yes witnesses. For Theorem 3 this follows from \(|\delta_i|<s_i\) in each row. Thus even prescribing this support leaves the same hardness. The polynomial-in-\(n\) test for fixed totals and the binary count certificate apply directly.

**Prescribed labels.** The labels specify empty cells, cells to fill only with conformists, cells to fill only with rebels, and positive cells in which either type is allowed. This is the \(0,C,R,F\) convention of the preceding interval criterion. We give an elementary bit algorithm. Use two independent totals \(x,y\) and the third \(n-x-y\), with a dummy zero column for two colors. Include the linear constraints that totals be nonnegative and any dummy column be zero.

In row \(i\), a conformist in color \(j\) requires count at most \(X_j-\lceil(d_i+t)/2\rceil\), and a rebel requires count at least \(X_j-\lfloor(d_i-t)/2\rfloor\). Impose both for an \(F\) cell, along with positivity of occupied cells, the row sum and the upper bounds \(c_i,r_i\) on sums over \(C,R\) cells respectively. These last subset bounds reduce to individual bounds or constant checks by taking complements in the row of at most three cells. They suffice to assign the types left over to \(F\) cells.

Thus each cell lower endpoint \(l_{ij}\) is the maximum of a bounded number of affine functions of \(x,y\), and each upper endpoint \(h_{ij}\) is a minimum of such functions. Their integer slopes are bounded by an absolute constant. The row conditions \(l_{ij}\le h_{ij}\), \(\sum_j l_{ij}\le s_i\le\sum_j h_{ij}\) expand to constantly many linear inequalities per row. Define
\[
 L_{ij}=\max\left(l_{ij},s_i-\sum_{\ell\ne j}h_{i\ell}\right),\qquad
 U_{ij}=\min\left(h_{ij},s_i-\sum_{\ell\ne j}l_{i\ell}\right).
\]
For each color \(j\) we need \(\sum_i L_{ij}\le X_j\le\sum_i U_{ij}\). These conditions suffice by integral flow from row supplies to color demands with the stated cell bounds. After subtracting lower endpoints, the cut for a subset of colors bounds its demand by the sum over rows of the lesser of the row's residual supply and its total residual capacity into that subset. For three colors every proper nonempty subset is a singleton or its complement, giving exactly these inequalities.

Each \(L_{ij}\) and each \(-U_{ij}\) is again a maximum of constantly many affine functions with bounded integer slopes. A sum of \(m\) such maxima is a maximum of affine functions obtained by taking one term per row. For each slope pair retain only the largest constant term. This list can be built one row at a time by adding each next term to each retained entry, then consolidating equal slopes. There are only \(O(m^2)\) slope pairs since each component is \(O(m)\). We obtain polynomially many linear inequalities with integer coefficients of \(x,y\) bounded in magnitude by \(O(m)\). The constant terms have polynomial bit length.

Finally, for any feasible integer \(x\), choose the smallest feasible integer \(y\). It is the ceiling of some lower bound \(y\ge(ax+b')/c\) with \(1\le c=O(m)\), including \(y\ge0\). Try each lower bound and each residue \(0\le r<c\). Substituting
\[
 x=r+cz,\qquad y=az+\left\lceil (ar+b')/c\right\rceil
\]
leaves only integer interval tests for \(z\) in the full inequality system. This is polynomial in the bit length, without any loop up to \(n\). For successful totals a polynomial-time integral flow recovers the cells. Trying the possible labelings of the \(b\) unspecified rows gives the stated extension.

As another consequence, a fixed number \(a\) of distinct input pairs \((c_i,r_i)\) gives a polynomial bit algorithm even with no labels supplied. Within each equal-pair class it suffices to enumerate the multiplicity of each pattern, since permuting those rows preserves all constraints. This gives at most \((m+1)^{a4^q}\) calls. With a conformist, the preceding compression theorem permits \(q=\min(k,3)\) for every relevant threshold, so binary search also computes the optimum on this class.

## Range and checks

For binary part counts with at least one conformist, the threshold problem is weakly NP-complete for every fixed \(t\ge-1\) and \(k\ge2\). For \(t\le-2\), splitting rows as evenly as possible and balancing the odd rows always suffices when totals are free, as in [Goto–Sano, Theorem 3.10](https://arxiv.org/pdf/2612.25267v1#page=7). The hardness for variable \(k\) follows by restriction. The positive case also proves weak NP-completeness of testing the sign objective \(\Lambda\ge T\) from binary differences alone, complementing their [Proposition 3.7](https://arxiv.org/pdf/2612.25267v1#page=6). None of the reductions establishes hardness in the explicit-graph model. The results concern existence of feasible integer cell counts, leaving enumeration of all such count tables outside their scope.

Run `python3 -B check.py` in this directory. The check first compares 20 two-color feasibility computations against literal vertex colorings on four small graphs. It then checks 36 fixed positive-threshold constructions, twelve sparse conformist variants, six zero-threshold constructions and twelve constructions for the last threshold. Its two-color solver propagates affine partial differences on intervals of possible global differences directly from the payoff inequalities. It does not enumerate the vertices of the binary reductions or assume the prescribed global difference. The extra-color arguments for these reductions rely on the proofs above.

The same script implements the prescribed-label search for three totals. It compares witnesses or infeasibility with literal vertex colorings on 28 labeled inputs (12 feasible and 16 infeasible) and checks a three-row case with \(10^{70}\) players of each type per row. These checks address feasibility and the returned totals. They do not implement the final flow reconstruction.
