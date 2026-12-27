# Two layers for an empty circuit of signature (3,2)

Let the five vertices of a full-dimensional lattice circuit in \(\mathbb Z^3\) be the only lattice points of its hull. Write its affine dependence as
\[
 \sum_{i=1}^3 w_i W_i=dD+eE,\qquad
 \sum_i w_i=d+e,\qquad w_i>0,\quad 0<d\le e.
\]
Then in affine lattice coordinates the W vertices are \(e_1,e_2,e_3\) and the other two vertices are \(E=0\) and \(D=pe_1+qe_2+e_3\), with coprime integers \(p\ge q\ge1\).

**The tetrahedron step.** In an empty lattice tetrahedron with designated vertex \(D\), the sum of the barycentric coordinate of \(D\) and one other barycentric coordinate is integer-valued on the whole lattice.

Indeed the opposite triangle is a lattice basis triangle. If its edge vectors from a corner did not generate the plane lattice, reducing a lattice vector outside their span over the integers modulo them would give a nonzero lattice point in the half-open unit parallelogram. Either it or its reflection in the parallelogram center lies in the triangle away from the vertices. Extend these vectors by a vector of height one for a primitive integral normal (Bézout). Thus the base can be taken as \(0,e_1,e_2\) and \(D=(u,v,n)\), \(n>0\).

Modulo one, barycentric coordinates of lattice points depend only on height \(k\), and are \(k(1,-u,-v,u+v-1)/n\), in the order \(D,e_1,e_2,0\). For \(n=1\) we are done. For \(1\le k<n\), the four fractional parts sum to a positive integer. Sum one would give a nonvertex lattice point in the tetrahedron, since removing integer multiples of the vertices preserves integrality. The same applies at \(n-k\). The two sums together count the nonzero fractional parts, so both equal two and none vanish.

After permuting the last three coordinates, write the residues at height one as \((1,-a,-b,-c)/n\) modulo one, with \(1\le a\le b\le c<n\). Each of \(a,b,c\) is coprime to \(n\) by nonvanishing. Sum two at height one gives \(a+b+c=n+1\), and at every \(1\le k<n\) gives
\[
 \lfloor ka/n\rfloor+\lfloor kb/n\rfloor+\lfloor kc/n\rfloor=k-1.
\]
Suppose \(a\ge2\), so \(n\ge5\). At \(k=2\) we get \(c>n/2\). Set \(s=n-c=a+b-1\). Then \(b<s<n/2\) and
\[
 \lfloor ka/n\rfloor+\lfloor kb/n\rfloor=\lfloor ks/n\rfloor
 \qquad(1\le k<n).
\]
For \(r=a,b,s\), the jumps from \(k\) to \(k+1\) for \(1\le k\le n-2\) occur at
\(J_r=\{\lfloor jn/r\rfloor:1\le j<r\}\), by coprimality. Hence \(J_s=J_a\sqcup J_b\). Adjoin \(0,n\) to each list. The first positive entry of the enlarged \(J_s\) equals that of the enlarged \(J_b\) since \(a\le b\). Call it \(m=\lfloor n/s\rfloor=\lfloor n/b\rfloor\ge2\). In both enlarged lists each gap is \(m\) or \(m+1\), by subtracting consecutive floors. No gap of the enlarged \(J_b\) can contain a new entry, since \(2m>m+1\). This contradicts \(J_a\ne\varnothing\). Thus \(a=1\), and the corresponding coordinate cancels that of \(D\) modulo one at every lattice point.

**Extension to the circuit.** Apply the step to \(D,W_1,W_2,W_3\), an empty tetrahedron because \(E\) is extreme. Renumber so the resulting integral affine function \(h\) is one on \(D,W_3\) and zero on \(W_1,W_2\). Then
\[
 h(E)=(w_3-d)/e\in(-1,1)
\]
by \(0<w_3<d+e\) and \(d\le e\). Thus \(h(E)=0\) and \(w_3=d\). This is the only point where the strict signature is needed for the height bound.

Take \(E\) as origin. The triangle \(E,W_1,W_2\) is empty, so its two edge vectors from \(E\) form a basis of the height-zero lattice as above. Adjoining \(W_3-E\) gives a lattice basis since its height is one. In it
\[
 D-W_3=(w_1/d)(W_1-E)+(w_2/d)(W_2-E).
\]
Both coefficients are positive integers and are coprime because \([D,W_3]\) is primitive. Exchange the first two vectors if needed. If \(p=q\), coprimality forces \(p=q=1\) and \(W_1+W_2+W_3=D+2E\).

## Sources and scope

- [Blanco and Santos, *Lattice 3-polytopes with few lattice points*, Theorem 3.3, pp. 8–9](https://arxiv.org/pdf/1409.6701#page=8) covers signatures (3,2), (2,2), (2,1). Their proof uses [White’s tetrahedron classification, Theorem 2.4, and Lemma 2.6](https://arxiv.org/pdf/1409.6701#page=6) with [Proposition 3.1 and Lemma 3.2](https://arxiv.org/pdf/1409.6701#page=7). Strict positivity here removes the exceptional boundary cases and the rectangle analysis. The later classification tables are unnecessary.
- The tetrahedron step proves the needed direction of White’s result. The jump argument condenses Karen Rogers’s elementary proof as given by [Khan and Rogers, *An Exposition of White’s Characterization of Empty Lattice Tetrahedra*, Proposition 16 and proof of Part 3, pp. 9–12](https://arxiv.org/pdf/1610.01981#page=9). Adjoining both endpoints makes the gap comparison uniform.
- The proof uses no classification, enumeration, or assumption on the ambient domain. It treats only the stated circuit. The tetrahedron step requires emptiness, so it does not apply to the separate witness with interior lattice points.
