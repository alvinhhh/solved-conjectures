# Equality and the two central vertices

For \(n>0\) and \(k\ge13\),
\[
         h(n,k)=\frac{379n}{260}
       \quad\Longleftrightarrow\quad
         k=13,\quad n=260u\ \text{for an integer }u\ge2 .
\]
The degree counts in degrees two through five at this density are \((96,96,62,6)u\). The fours induce \(u\) diameter-nine trees of the [specified form](PROOF.md). The restrictions on sizes are exact. The counts alone need not ensure saturation.

## Exhausting the budgets

By coprimality \(260\mid n\), so [the finite bound](THIRTEEN-FINITE.md) applies. Its small-peak and maximum-degree-at-most-four cases are strict. In [the allocation](THIRTEEN.md), every surplus including in a pooled account must vanish. Keep its notation.

Whole cubic components, rows and all ordinary cubic paths have strict slack. The surviving possibilities are cycles, \(Z,Y,T\). No degree can exceed five because degrees six and above have strict slack. Thus fives are peaks, with no special transfers and no shortfalls across equal edges by the finite argument. A five with two or more equal neighbors spends at most \(3(387.5)<1355\), and a pair with just each other as equal neighbors has \(s=2\), ruling out large direct bills. Every five is therefore a hub, paying exactly 271 per slot. It can do this only at five fours. Any nonpeak four with more than one higher neighbor would have strict slack from the extra 271.

Isolated peaks of internal degree zero would now need two cycle inputs, since one of order \(q-1\) is required and a second of order at least \(q-2\) follows by avoidance. But \(2B-2(55)<A\). Isolated pairs, small triangles, peaks of internal degree four, and exceptional recipients all have strict slack. A peak of internal degree two cannot have zero deficit with no surplus. Its two lower charges cannot sum to \(A=705\). Doubled, they belong to
\[
 \{720,899,900,1078,1079,1080,\ 485,665,\ -110,\ 243,422,\ 775,595,594\},
\]
disjoint from its reflection about 705. The first six possibilities are \(2B\) plus at most two increments of 179 or 180. Indeed a peak cannot be the sole qualifying high neighbor at a low between two \(Z\)'s. The other entries cover \(Y\), cycles, \(T\) and direct bills.

Consider the triangle formed by a short peak between peaks of internal degree three. Its four lower bills cannot sum to \(3A=2115\). Either some bill is at most 450, giving at most \(450+3(540)=2070\), or all four are at least 539. Thus the triangle would have to send a strictly positive charge to a nonpeak.

## Excluding other shares

For nonpeaks apart from branches, double attachments and centers, the allocation gives the following possibilities.

* At \(g=q-1\) all estimates are strict except possibly for a constrained vertex paying its end and its unique short neighbor. Such a vertex has no room for a triangle incidence. Its end must have at least one \(Z\), since \(457.5+314<W\) otherwise.
* With \(g\le q-2\), the three-double-attachment estimate is strict. The case of two such attachments without a center could balance only with a lower refund of 488, unavailable among the surviving cubic components. With \(i=j=\ell=0\) and a single higher neighbor, three lower bills cannot total \(W\), as their doubled values belong to \(\{243,422,775,595,594\}\), no three summing to 1952. In fact at most one 775 gives at most 1965, needing a pair totaling 1177 when it occurs once, and two would require 402. No such pair or remaining entry occurs.
* All other estimates are strict except possibly \(\ell=2\). With two active centers \(g=q-4\). A lower slot would require a supplying center, giving strict slack, or cost at most zero, impossible since no surviving lower input of that prefix order has two high neighbors. Thus there is one remaining equal edge. It is a bridge carrying no share. Call this vertex a root.

In particular no nonpeak paying a triangle charge can balance. Neither can a nonpeak paying a regular short share, unless constrained. The excluded shapes have only bridges or no available slot. The opposite side of a constrained transfer cannot also be constrained, even on a different short neighbor, by uniqueness of the short neighbor. If that opposite side is a peak of internal degree three, a non-\(Z\) slot gives it strict slack. A \(Z\) slot is impossible by the path replacement in the allocation, since the end at the constrained vertex has a \(Z\). The other peak possibilities have already been excluded or would require a full rule 1 charge. Thus no constrained case survives. No peak of internal degree three remains, since without a short neighbor it pays at most \(C<A\). This also excludes any remaining short peak.

## Pairing the roots

Adjacent double attachments give strict slack in every feasible case, since \(2(733)>4M-2W\) and \(854+612>4M-2W\). Adjacent centers do as well since \(2(612)>4N-2W\). All nonpeaks with \(i=1\) outside double attachments, and all with \(j=1\) outside double attachments, have been excluded. Therefore each branch leads to a double attachment, each double attachment to a center, and each center to a root. A center's last neighbor cannot be a branch or a double attachment by their prescribed neighborhoods, even for an inactive transfer.

Every root receives two active transfers of \(O\) each since \(2O=W\). No order-\((q-4)\) prefix at the root can enter via either active center. It would require an order-\((q-7)\) branch prefix and save at least 207.5 there, reducing the transfer. Thus **every** such prefix enters by the remaining equal edge. This edge cannot lead to an inactive center. Indeed that center would need order \(q-3\), and entry via either of its own double attachments would save at least \(612>O\), giving strict slack. Hence it must use an order-\((q-4)\) prefix at the root avoiding itself, which we have just excluded. Consequently every center is active and the roots are paired.

The two branches at each double attachment, and the two double attachments at each center, must all attain the full values \(M,N\) since \(O=2N-W,\ N=2M-W\). Every branch needs two bills of \(F\) because \(M=2F-W\). Each is an end with three \(Z\)'s at 540 apiece. This exhausts all fours and all hub incidences. Thus no \(T,Y\) or cycle can remain, and every low is between two \(Z\)'s.

One pair of roots gives four centers, eight double attachments, sixteen branches and 32 ends, with 96 supports, 96 low incidences counted at one half per support-low edge, and 30 internal incidences at hubs. For \(u\) pairs this gives exactly the degree counts in the statement. An increasing path has at most two vertices below the fours, then at most ten fours, or at most nine and a hub. A ready end requires order \(q\), so \(q=12\).

Finally, [the one-tree obstruction](RINGS.md) excludes \(u=1\). Specifically, insert from a central vertex to a support in its own half. The intact half can now use nine fours only by ending at a leaf with no higher exit. In the other half the components on fours have diameter at most seven. There are at most two vertices below four and two above, so neither choice reaches thirteen. Conversely the [ring construction](RINGS.md) with \(D=9,\ t=30\) supplies every \(u\ge2\).
