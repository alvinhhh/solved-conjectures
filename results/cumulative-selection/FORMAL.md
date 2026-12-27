# Lean scope for the 41/19 comparison

[SelectionAnswer.lean](../../lean/SelectionAnswer.lean) proves the comparison step of the [equalization argument](equalization/PROOF.md), conditional on the score shape and numerical certificates. The namespace is `CumulativeSelection`.

**Theorem.** `all_horizons` takes any size \(n\), a real matrix with weakly decreasing rows and a terminal zero in each row, and the same greedy order at every horizon. It assumes `Shape` and the availability of a `Budget` at each positive horizon and each benchmark permutation. It proves
\[
 19 F_k(\sigma)\le 41 F_k(\pi)
\]
simultaneously for all these horizons and permutations. The proof includes zero rewards. More generally, `compare_order` works for a single budget and any real factor \(\rho\ge1\).

Rows are relabeled in the order chosen. At any step the only hypothesis on the choice is the score comparison against each row still available. Thus any consistent tie breaking suffices. An assignment of distinct positions below \(n\) to the \(n\) rows is a permutation. The collected reward for position \(i\) sums the actual row entries from column \(i\) through \(k-1\).

## Correspondence with the proof

All Lean positions and time indices start at zero. The lengths \(k,T\) do not shift. Write \(K=k+1\) as in the paper. A Lean cutoff \(x\) means a row of \(x\) initial ones, so in the paper the cutoff is \(x+1\). Consequently
\[
 u(x,t)=\phi((x+1)/(t+1)).
\]
The coefficient of the row with \(j+1\) initial ones is \(S(j)-S(j+1)\). The proof telescopes these differences and derives the row rewards, the comparison for a single cutoff, its extension by nonnegative linear combinations, the monotonicity of winning scores, the saving on rows already chosen, and the final summation by parts. It uses all \(n\) greedy steps, setting the winning score at index \(n\) to zero.

Here is how the written certificates give the hypotheses, using the notation of §§1–2. The subscripted quantities on the right are one-based. Let \(i(a)\) be the zero-based position of row \(a\) in the benchmark.

* For \(a<k\) take \(m(a)=m_{a+1}-1,\ D(a)=D_{a+1}\). For \(a\ge k\) take \(m(a)=k,\ D(a)=0\).
* For \(T>0\) take \(V(T)=V_{\min(T,k)}-1\). For \(t<k\) take \(W(a,t)=W_{i(a)+1,t+1}\), and use zero for \(t\ge k\). At positive \(T\) the cumulative weight is \(A_{i(a)+1}(\min(T,k))\).
* The cover inequality is (2) at cutoff \(z+1\) when \(i(a)<z\), and follows from nonnegativity otherwise. The cap inequality follows from \(Z_{i(a)+1}\ge K\) when \(i(a)<k\), and from \(m(a)\le k\) otherwise.
* Balance through \(T=k\) is (3) after reindexing by the permutation. To extend it past \(k\), (2) at \(i=1,x=K\) and \(u_K(t)\le1\) imply \(A_1(k)\ge k\), hence \(V_k\ge K\). All later terms in the extended balance vanish.
* The dilation inequality in `Shape` follows from (1) at the knots in \((x+1)/(a+1)\), with \(z=(a+1)/(t+1)\). Between knots the earlier score is concave and the current score is affine. At \(x=a\) there is equality and beyond the last knot both scores equal one. The other shape inequalities follow directly from the definition of \(\phi\).
* For the gap inequality take \(a<\min(x,k)\). At an interior knot \(x+1=p_\ell(a+1)\), if \(x\le k\), its left side is \(\rho q_\ell(m_{a+1}-B_\ell(a+1))\), bounded by the definition of \(D_{a+1}\) or by the first cap if \(a=0\). If \(x\ge k\) the left side is nonpositive. At \(x=a\) the left side vanishes and the right side is nonnegative. At and beyond the last knot use \(m_{a+1}\le\min(r(a+1),K)\). Between knots, the right side minus the left is concave, since the previous score and \(\min(x,k)\) are concave there and the current score is affine.
* For the exceptional horizon \(k=1\), set \(m(a)=1,\ V(T)=1,\ D(a)=0\). The only nonzero weight is \(1/\phi(2)\) for the first benchmark row at time zero. It lies between \(1\) and \(\rho\), which gives the cap and balance. Cover follows by construction and the gap follows from \(u\le1\).

These substitutions, the verification of the particular score and budgets, the running time, and the lower bounds are outside the Lean theorem. The general comparison does not rely on the scripts checking the particular numerical choices.
