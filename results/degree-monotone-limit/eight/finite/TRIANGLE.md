# A triangle group and two stars

For the order-eight case of Žarko Ranđelović’s Problem 15 (arXiv:2612.26514), there are connected ready saturated graphs of order \(104+7R\) and size \(149+10R\) for \(3\le R\le7\). Thus \(7e-10n=3\) at orders **125, 132, 139, 146, 153**, with maximum degree five and at least three high peaks. A path is simple, has order equal to its vertex count and is increasing if its degrees are nondecreasing. Saturation means absence of an increasing path of order eight and presence after each missing-edge insertion with both endpoint degrees recomputed. Readiness means that raising just one label by one, at any vertex, gives either a seven-path ending there or an eight-path.

Use the potential triangle group of [CLUSTERS](CLUSTERS.md) as an actual building block. Together with the stars of STARS and the two-matched-hub row scheme of SHARP this takes the parameters of ALL to \(K=1,S=2,M=P=0,J=2,b=0,v=R-2\), with all other defect parameters zero. This is a construction beyond the budget of the classification in ALL. No necessity of that classification here is presumed.

## Graph

Use distinct labels throughout, with indices starting at zero. The two vertices \(B_0,B_1\) have degree five. Join \(w,a\) together, join them respectively to \(B_0,B_1\) and give each two neighbors \(h_{0,0},h_{0,1}\) and \(h_{0,2},h_{0,3}\), respectively. Join \(h_{0,0},h_{0,1}\) together.

For \(i=1,2\), join \(C_i\) to \(B_0\) and to three arms \(W_{i,k}\) for \(0\le k<3\). Each arm has three further neighbors \(B_{(k+1)\bmod2}, h_{i,k},U_{i,k}\). Complete each \(h_{i,j}\) to degree four with new vertices \(z_{i,j,l}\) in order from \(l=0\). Form a cycle on the 28 such vertices in lexicographic order of \((l,j,i)\), subdividing every edge once with a distinct low vertex.

Use \(R\) paths \(r_{i,0},\ldots,r_{i,5}\). Modulo \(R\), join \(r_{i,0}\) to \(r_{i+1,5}\) and give \(r_{i,1},r_{i+1,4}\) a common neighbor \(A_i\). Match \(D_0,D_1\). For \(R=3\) take the ordered list of positions \((0,2),(1,3),(0,3),(2,2)\), otherwise \((0,2),(1,2),(2,2),(3,2)\). Give the first two positions neighbor \(D_0\) and the last two \(D_1\). Every remaining position in columns 2 and 3 of row \(i\) gets neighbor \(A_{i-2\bmod R}\).

There are six unfilled positions to degree four at the \(A,D\) vertices combined. Fill them in increasing order of label, all \(A\)'s first, with \(q_0,\ldots,q_5\). For each \(t\) give \(q_t\) and \(U_{1+\lfloor t/3\rfloor,t\bmod3}\) two new common low neighbors. This specifies all edges.

The degree counts at two through five are \((40+2R,40+4R,22+R,2)\). Every \(h\) and each \(B\) is a high peak, meaning a vertex of degree at least four without a strictly higher neighbor. The triangle group allows at most five high vertices on any increasing path entering via an \(h\), since its two arms have respectively two adjacent tips and two independent tips, and a step to a \(B\) is final. The same bound holds in each star. At most two lower vertices precede these high vertices. A row gives at most two lows then four cubics before a terminal \(A\), or three cubics before a matched \(D\) and its mate. A \(q\) gives at most two lower vertices including itself. Thus there is no increasing eight-path.

## Exact certificates

Run `python3 -IBO triangle_blocks.py`. The standalone checker rejects loops and duplicate edges, checks degree counts and peaks, connectivity and size, and exhausts all simple increasing extensions from every start up to order eight in the initial graph. It then tests readiness at each vertex with just that label raised. For each missing edge it inserts the edge, recomputes both endpoint labels and finds an eight-path through one of them, without reusing readiness certificates. The search builds a prefix backwards from the designated vertex and tries forward continuations from that vertex. Every witness is checked for length, distinctness, adjacencies and label comparisons.

For a second check run `python3 -IBO triangle_blocks.py --reference`. This supplies the same generator to the verifier in small_witnesses.py, which first tries reusing a single-raise path at the lower endpoint and searches again in cases of interference. The numbers of insertions checked, in increasing order, are 7571, 8457, 9392, 10376 and 11409. These are upper witnesses only. They do not establish global minimality of 125.

## Further orders

Every order \(125+7k\), \(k\ge0\), has a ready saturated witness with the same excess three, maximum degree five and at least three high peaks, allowing disconnected graphs. Choose the base order \(125+7(k\bmod3)\) and add \(\lfloor k/3\rfloor\) copies of the ready 21-vertex, 30-edge block from the [finite construction](PROOF.md). It consists of three rows with the same low matching convention, giving the four cubics of row \(i\) the respective neighbors \(A_i,A_{i+1},A_{i+2},A_{i-1}\) modulo three. The checker also verifies this block and all 180 insertions. Readiness persists by taking paths inside the affected component. For a cross-edge the lower-degree endpoint's readiness path still works internally or extends by the edge. The five connected witnesses above avoid any need for padding through order 153.
