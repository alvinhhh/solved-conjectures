# Ready blocks with small excess

For [Ranđelović's Problem 15](https://arxiv.org/pdf/2612.26514#page=12), write
\[
 C(n)=\left\lceil 1025n/718\right\rceil,\qquad a(n)=718C(n)-1025n.
\]
The [finite cutoff](CUTOFF.md) gives \(h(n,8)\in\{C(n),C(n)+1\}\) for every \(n\ge34\). Here are two tests deciding the value in 659 of the 718 residue classes for \(n\ge364\).

* If \(a(n)\ge c_{a(n)\bmod5}\) with \((c_0,c_1,c_2,c_3,c_4)=(0,136,252,168,84)\), the answer is \(C(n)\).
* If \(1\le a(n)\le83\) and \(5\nmid a(n)\), the answer is \(C(n)+1\) by [near-equality rigidity](NEAR.md). This test already holds for \(n\ge34\).

We prove the first assertion. The construction uses the [order-eight proof](../PROOF.md) and the previously certified [finite blocks](PROOF.md). Call \(D=718e-1025n\) the excess of an \(n\)-vertex graph with \(e\) edges. Replacing two ordinary groups by a star preserves four incidences at degree five and increases \(D\) by 84. A second family has two end peaks at each arm and gives the small base \(D=136\) on just 334 vertices. The \(D=84\) graph shows why the rigidity cutoff at 83 cannot be increased.

## Edge list by indices

All indices start at zero. Distinct names denote distinct vertices. The following list specifies every edge. In both families choose \(v\in\{0,1,2\}\). Write \(M\) for the number of ordinary groups, \(s\) for the number of stars, \(K\) for the number of degree-five vertices \(B\), and \(L\) for the number of matched hubs \(D_i\). In both families take \(T=3M\) vertices \(Y\).

* In the first family take \(0\le s\le3,\ M=20-2s,\ K=8,\ L=10\).
* In the second family take \(s=1,\ M=8,\ K=4,\ L=4\).

**Ordinary groups.** For \(0\le i<M\), join \(w_{i,0}\) and \(w_{i,1}\). Join \(w_{i,j}\) to \(B_{(2i+j)\bmod K}\) and to \(h_{i,2j},h_{i,2j+1}\). Join \(h_{i,a}\) to \(Y_{3i+a}\) for \(a=0,1,2\). Match \(Y_t\) to \(Y_{t+T/2}\) for \(0\le t<T/2\).

**Stars.** For \(0\le p<s\), write \(u=2M+4p\). Join the center \(C_p\) to \(B_{u\bmod K}\) and to three arms \(W_{p,j}\), \(0\le j<3\). In the first family each arm has three further neighbors
\[
              B_{(u+1+j)\bmod K},\qquad h_{M+p,j},\qquad U_{p,j}.
\]
The \(U\)'s are cubic singletons with two low neighbors specified below. In the second family use a second end peak \(h_{M+p,j+3}\) in place of \(U_{p,j}\).

**The subdivided cycle.** For \(0\le i<M+s,\ 0\le k<9\), create \(z_{i,k}\). In the second family include also \(9\le k<18\) for \(i=M\). Join \(z_{i,k}\) to \(h_{i,a}\), with
\[
 a=\begin{cases}
 k\bmod4&i<M,\ k<8,\\
 3&i<M,\ k=8,\\
 \lfloor k/3\rfloor&i\ge M\text{ in the first family},\\
 k\bmod6&i=M\text{ in the second family} .
 \end{cases}
\]
Order the \(z\)'s cyclically by \((k,i)\). Insert a distinct degree-two vertex \(x\) between every consecutive pair, with no direct edge between them.

**Rows.** Set \(R=L+v\). Use paths \(r_{i,0},\ldots,r_{i,5}\) for \(0\le i<R\), and join \(r_{i,0}\) to \(r_{i+1,5}\), with indices modulo \(R\). Join \(A_i\) to \(r_{i,1}\) and \(r_{i+1,4}\) modulo \(R\). For \(0\le i<L\), join \(D_i\) to \(r_{i,2},r_{(i-3)\bmod L,3},q_{3i+2}\), and match \(D_{2j}\) to \(D_{2j+1}\) for \(0\le j<L/2\).

For \(0\le i<L\), attach \(q_{3i}\) and \(q_{3i+1}\) to \(A_i\) if \(i\ge v\), and to \(A_{L+i}\) otherwise. When \(i<v\), use the two positions freed at \(A_i\) for \(r_{L+i,2},r_{L+i,3}\). In particular the \(D\)-assignments still use modulus \(L\) when the row-end assignments change to modulus \(R\).

**Remaining low vertices.** For \(0\le t<6L\), join \(y_t\) to \(q_{\lfloor t/2\rfloor}\). Its other neighbor is \(Y_t\) when \(t<T\). In the second family \(6L=T\). For \(t\ge T\) in the first family write \(t-T=6p+2j+\epsilon\) with \(0\le j<3,\ \epsilon\in\{0,1\}\), and use \(U_{p,j}\).

## Counts and path bounds

In the first family the counts of degrees \(2,3,4,5\) are
\[
           (260-9s,\ 310-12s,\ 140-5s,\ 8)+v(2,4,1,0).
\]
The degrees follow from the incidences. In particular the \(2M+4s=5K=40\) incidences at \(B\)'s are assigned cyclically, and each \(U\) has precisely two \(y\)'s. Hence
\[
              n=718-26s+7v,\quad e=1025-37s+10v,\quad D=84s+5v.
\]
In the second family \(2M+4s=5K=20\). The counts are \((122,142,66,4)+v(2,4,1,0)\), giving \(n=334+7v,\ e=477+10v,\ D=136+5v\). Each of the six end peaks on the star has three \(z\)-neighbors.

No increasing path has order eight. In a row there are at most two low vertices, then at most four cubics before a terminal \(A\), or at most three before a \(D\) and its mate. Via a \(q\) the lower part has order at most two. In an ordinary group the lower part through \(Y\) has order at most three and through \(z\) at most two. Starting at an \(h\) one can visit at most four high vertices in the group, including any terminal \(B\). In a star a path entering through \(z\) has at most two lower vertices before the five high vertices \(h,W,C,W',h'\) or their variants ending in \(B\). A path entering through \(U\) has at most two lower vertices before the first arm. No path can go on from a \(B\). Reaching \(C\) takes at most five vertices and \(x,z,h,W,C\) attains five. Its three equal neighbors all have higher neighbors.

For intuition, the star's peak \(h_{M+p,i}\) has a seven-path from either other arm \(j\), of the form
\[
               x,z,h_{M+p,j},W_{p,j},C_p,W_{p,i},h_{M+p,i}.
\]
The choice of a third arm gives the avoidance needed for two such peaks. In the first family replacing the last vertex by the raised \(U_{p,i}\) gives a seven-path there. A raised \(y_t\) incident with that \(U\) has an eight-path
\[
          y_{t'},q_{\lfloor t/2\rfloor},y_t,U_{p,i},W_{p,i},C_p,W_{p,j},h_{M+p,j}
\]
using the other low \(y_{t'}\) at the same \(q\). The finite certificate below checks all second-endpoint interference, including insertions that do not use the new edge.

## Exact verification

Run `python3 -B -O families.py` in this directory. The [standalone checker](families.py) constructs the simple graph, checks connectedness, recomputes all degrees and counts, and tests the original path bound by extending simple increasing paths from each start up to order eight. It checks \(g(C)=5\) and the neighbor types at every center. It then certifies readiness and every nonedge by the following two set operations. Both use only short paths of the original graph.

1. For a vertex \(u\), grow all simple increasing prefixes backward from \(u\) with its label raised by one. For each possible second vertex \(v\) and length \(k\), choose one increasing suffix of length \(k\) starting at \(v\) with just \(v\) raised, if one exists. Store a bit set of its possible roots and, for each vertex, the roots whose chosen suffix contains that vertex. For a prefix of order \(a<8\) ending at \(u\), take suffix length \(8-a\), retain \(d(v)\ge d(u)\), and remove every root whose suffix meets the prefix. Every remaining nonneighbor \(v\) gives a simple increasing eight-path using \(uv\). The two raises preserve the comparison across \(uv\) and neither can affect the other piece.
2. Also retain every increasing suffix starting at the raised \(u\). A prefix and a suffix meeting only at \(u\) with orders summing to nine give an eight-path using old edges. When \(v\ne u\) is raised as well, only the outgoing comparison at \(v\) can worsen. Remove precisely the second vertices that violate this comparison. A vertex outside the path or last on it is always allowed.

For readiness at \(u\) the checker requires either a seven-prefix through the raised \(u\) or a single-raise eight-path of the second kind. For saturation it orders pairs by degree, breaking ties by index, removes existing edges, and tests all remaining pairs against the union of the two certificate sets, checking the reverse orientation on any exceptions. The total number covered must be \(\binom n2-e\). Choosing only one suffix per root in the first operation is safe because every nonedge is actually covered. No completeness assumption on this choice is needed.

The following are the counts for \(v=0\). The two readiness columns partition the vertices by giving precedence to the seven-prefix certificate. All fifteen choices of the parameters pass.

| \(n\) | \(e\) | \(D\) | Ending seven | Eight only | Nonedges covered |
|---:|---:|---:|---:|---:|---:|
| 718 | 1025 | 0 | 478 | 240 | 256378 |
| 692 | 988 | 84 | 461 | 231 | 238098 |
| 666 | 951 | 168 | 444 | 222 | 220494 |
| 640 | 914 | 252 | 427 | 213 | 203566 |
| 334 | 477 | 136 | 220 | 114 | 55134 |

As a separate check run `python3 -B -O witnesses.py`. The [witness verifier](witnesses.py) shares only the edge generator. It inserts each of the 2,985,470 missing edges across all fifteen graphs into adjacency sets, recomputes the endpoint degrees and checks eight distinct vertices, seven edges, and all successive label comparisons in the resulting graph. It first tries a stored readiness path from the lower endpoint. When the other endpoint occurs on this path, it searches for a new path by joining two segments meeting only at a raised vertex. These searches need only produce a valid witness in each case. The verifier also checks the original path bound and every single raise directly.

## Consequence for the finite bound

The five base excesses in order of residue modulo five are \(0,136,252,168,84\). Each also has increments 5 and 10 from the two extra row choices. For larger increments divisible by five use the ready blocks of orders 21, 28 and 35 in the [finite proof](PROOF.md), supplying 15, 20 and 25. Every multiple of five from 15 on is a sum of these, by reduction by 15 to one of 15, 20 and 25. Readiness guarantees saturation of disjoint unions, since for a cross-edge the smaller-degree endpoint's single-raise certificate either works internally or extends by the edge. Thus all \(a\) in the stated classes are realized at some order.

For the uniform threshold, let \(L(0)=0\), and for \(1\le a\le717\) let \(L(a)\) be the minimum of \(n_i+L(a-D_i)\) over positive block excesses \(D_i\le a\), with the empty minimum infinite. Use all thirteen blocks in the [finite proof](PROOF.md), and the fifteen instances above. The [arithmetic check](residue.py) gives the following values.

| \(a\bmod5\) | Least \(a\) | Number attained | Largest finite \(L(a)\) |
|---:|---:|---:|---:|
| 0 | 0 | 144 | 770 |
| 1 | 136 | 117 | 768 |
| 2 | 252 | 94 | 1081 |
| 3 | 168 | 110 | 918 |
| 4 | 84 | 127 | 923 |

Since \(\gcd(1025,718)=1\), an order realizing \(a\) is congruent to the prescribed \(n\) modulo 718. For \(n\ge364\), \(L(a)\le1081<n+718\) thus implies \(L(a)\le n\). Fill the difference with zero-excess blocks of order 718. The [finite cutoff](CUTOFF.md) gives the matching lower bound. Hence 592 classes attain \(C(n)\) throughout this range, and the 67 strict classes are disjoint from them. This leaves 59 classes undecided by these tests.

Run `python3 -B -O residue.py` for the recurrence, the two class counts and a direct check of one full period starting at 364.
