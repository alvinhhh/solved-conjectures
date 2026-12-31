# A graph on 26,828 vertices without taking a cover

The [order-ten construction](TEN-BLOCK.md) can be used at its original size. We give explicit connections and check the separation conditions in its path argument. For a separate direct check see [ten_graph.py](ten_graph.py). Thus the upper bound on the progression
\[
                 h(26828m,10)\le38840m\qquad(m\ge1)
\]
has both a construction proof and a finite certificate.

## The connections

Indices begin at zero except for the positions 1 through 6 along a row. Use subscripts on rows modulo 60. Write \(L_i,R_i\) for the two endpoints of row \(i\).

* Join \(L_i\) to \(R_{i+1}\) through a fresh pair of adjacent lows. Attach \(I_i\) to \(L_i,R_{i+2}\).
* Use \(J_{i,j}\) for the vertex adjacent to position \(2+3j\) on row \(i\), with \(j=0,1\). Attach it to vertex \(2\lfloor i/15\rfloor+j\) on cycle \(i+j\bmod15\), each cycle numbered cyclically from 0 to 7.
* Use two groups of twenty stars, indexed from 0 through 19 in each group. Row \(i\) gives a leaf to star \(i\bmod20\) of the first group from position 3, and one to star \((i+\lfloor i/20\rfloor)\bmod20\) of the second group from position 4.
* Number the 600 short supports in any order. Number the 400 trees \(D_t\) modulo 400. At their four parents in order, two per side, number the pairs of leaves \(0,1\), \(2,3\), \(4,5\), \(6,7\). Use the three selected leaves \(0,4,6\) in that order for \(y_{t,j}\), \(0\le j<3\). Pair \(y_{t,j}\) with \(y_{t+200,j}\). Join each \(y_{t,j}\) through a separate mixed low to short support \(3t+j\bmod600\).
* Within each tree number its 21 long supports from 0 through 20. Use a fresh ordinary low between long support \(j\) at \(t\) and long support \(j\) at \(t+1\), for every \(t,j\).
* List the parents in four batches of 400 by parent index and within a batch by tree index. Next list the 40 star centers, then the two central vertices per tree in two batches of 400 by side and within a batch by tree index. Entry \(i\) goes to hub \(i\bmod488\).

These prescriptions give the required degrees and multiplicities. Each internal tree vertex has its own hub incidence, each hub receives five incidences, and at least three of these are from parents or star centers since the corresponding initial segment has length \(1640>3\cdot488\). The cycle formula hits every slot exactly once since a slot specifies \(j\), the quotient on division by 15, and the residue of \(i\). The star formula gives three leaves per star, one from each batch of 20.

## Separation actually needed

Apply the path witnesses of [the block proof](TEN-BLOCK.md) to this graph. We verify the places where the girth condition was used.

1. At a hub, choose the prefixes through the parents and star centers. The parents there are in different trees, and no two tree indices occurring among them differ by 200. Indeed the possible differences of indices from distinct parent batches are congruent modulo 488 to one of \(\pm400,\pm800,\pm1200\), never \(0,\pm200\). Within a batch the residues are distinct. There is at most one star center. The chosen prefixes to a parent use only its own tree and a \(Y\) pair with a mixed low from that tree and its partner. A star-center prefix uses a row and a low pair. The prefixes are therefore disjoint before the hub. In the internal-vertex insertion case, deleting choices that use the raised internal vertex's block removes at most one choice, and avoiding the other endpoint removes at most one more.
2. Opposite endpoints of an ordinary low lead to different trees and the two members of a \(Y\) pair do also. These are the two alternatives required for the isolated-low witnesses. At a mixed low the other low of the same short support is exactly the low at the partner \(Y\). It is used just once, as the first vertex. Its edge to the partner is irrelevant since paths need not be induced.
3. Consecutive rows share just one low pair. Thus different rows cannot give mutual obstruction in the paired-low argument. The two rows at any \(I\) have distance two in cyclic order, hence share no low pair. Rows at leaves of one star are distinct and nonconsecutive. For the second group write \(i=20b+r\), \(0\le b\le2\), \(0\le r<20\). At fixed star \(r+b\) is constant modulo 20. With \(b>b'\) the possible differences \(i-i'\) are \(19,39\) for \(b-b'=1\) and \(38,58\) for \(b-b'=2\). None is \(1\) or \(59\).
4. For two row or cycle vertices at different degree-four blocks, if either uses a star, use its alternate entrance at a different leaf chosen to avoid the second vertex's entire cubic block. Two alternative leaves with distinct rows are available. Thus even though some pairs of rows share both a star and an \(I\), this causes no obstruction. In the remaining case the degree-four blocks are of type \(I,J\). Two different cubic blocks cannot share two such blocks. Indeed two cycles share none, each row uses two distinct cycles at its \(J\)'s, and two rows share at most one \(I\). This is the precise four-cycle exclusion needed when there is just one alternative on each side.

All other witnesses use only the internal shapes, the degree labels and the declared distinct ports. This gives the same saturation and readiness conclusions with no multiplication of the counts.

## Independent finite check

Run the following with a recent Python 3 in the directory of this note.

```sh
python3 -IB ten_graph.py
```

The program checks symmetric simple adjacency and degree counts. It enumerates old nondecreasing paths by extending from every vertex with no repetition. In the raise and insertion tests the path search is only a witness generator. After restoring the graph each reported path is checked edge by edge against the original adjacency lists and specified changes, with all labels recomputed from the lists. All checks are active with optimization enabled.

Orient each missing pair by the lexicographic order of degree and vertex index, with \(x\) the earlier endpoint. Choose a verified single-raise witness \(P_x\) at \(x\). If the later endpoint is outside \(P_x\), the witness of order ten persists unchanged, or one appends the new endpoint to a witness of order nine ending at \(x\), using the order of the degrees. Exactly the later nonneighbors *in* \(P_x\) need their own insertion witnesses. The number of later nonneighbors is computed from the rank of \(x\) and its later neighbors, so no quadratic table is needed.

The check gives

```text
order 26828 edges 38840
old maximum 9
single raises 26828 ending nine 17228 ten 9600
outside witness 359696033 explicit insertions 122505
all insertions 359818538
```
