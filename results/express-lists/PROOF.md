# Two pointers with logarithmic append state and double-logarithmic overhead

[Source, Lerner and Lerner, §9](https://arxiv.org/pdf/2612.15821#page=29) · [Exact checks](verify.py)

Write $\lg=\log_2$. A capacity of $n\ge1$ means vertices $0,1,\ldots,n-1$, in insertion order. A shorter log is just a prefix. Every positive vertex has a pointer to its predecessor and one more pointer to a smaller index, possibly also the predecessor. Distance counts actual edges. The second pointer is a function of the index and the declared capacity only. We first answer the additive-overhead and append-state questions together.

**Theorem.** For capacity $n$, the maximum distance from any index to any earlier one is
$$
\lg n+O(1+\lg\lg(n+2)).
$$
The upper bound uses $O(1+\lg n)$ retained hashes and a fixed table of $O(1+\lg n)$ words. Computing either target takes $O(1)$ word operations, including integer division, shifts, bit operations and table access on words of $O(1+\lg n)$ bits. The counting lower bound follows from binary branching. There is also a single unbounded list with the same asymptotic bound in the source index.

The construction combines the persistent tree in the authors' discussion of append state with the binary Papillon routing rule of their block jumplist. The key is to give up a small fraction of the leaves. We arrange **two consecutive unused skip pointers** in every short interval of levels belonging to a digit. They implement a local route without adding any vertices to a root-to-leaf path.

## 1. Labels and levels

Set
$$
H=\max(2,\lceil\lg n\rceil),\quad
s=\lceil(\lg H)/8\rceil,\quad L=40s,\quad
J=\lceil H/L\rceil,\quad B=JL.
$$
A digit consists of $L$ bits divided into $20s$ aligned pairs. Use the $R=4^{20s}-3^{20s}$ digits containing at least one pair $00$, ordered by numeric value. Encode each nonnegative integer $y<R^J$ in radix $R$ with $J$ digits, replacing each digit by the corresponding allowed bit string, numbering from zero. The resulting $B$-bit labels $C(y)$ are strictly increasing. Number bits from zero at the low end. We have enough labels, since
$$
(3/4)^{20s}\le2^{-8s}\le1/H,\qquad
R^J\ge2^B(1-1/H)^H\ge 2^H/4.
$$
Here $J\le H$, and $(1-1/H)^H$ is increasing for $H\ge2$. In particular $R^J\ge n/B$.

Partition into blocks of $B$ vertices, possibly ending with a partial block. The end of complete block $y$ is $E(y)=(y+1)B-1$. For each block $y+1$ use the label $C(y)$. Think of it as adding leaf $y$ whose value is the already existing $E(y)$. The level-$i$ vertex of this block is
$$
A(y,i)=(y+1)B+i\quad (0\le i<B).
$$
Use the convention $A(y,-1)=E(y)$. Block zero uses the all-zero label only for local routing.

### Tree pointers

At a one bit $i$ of $C(y)$ let $v$ be the last leaf with the same bits above $i$ and a zero at $i$. It exists, since simply clearing the one gives an allowed label. Then $v<y$. Set the second pointer of $A(y,i)$ to
$$
A(v,i-1)=(v+1)B+i-1.
$$
At a zero bit we need only the predecessor for tree routing. We specify the other pointer below.

From the end of a complete block $y+1$ we can reach $E(t)$ for **any** $0\le t\le y$ in exactly $B$ steps along this route. At $A(w,i)$ maintain $w\ge t$ and agreement with $C(t)$ above $i$. For equal bits use the predecessor. For unequal bits the current bit is one and the target bit zero. The pointer just defined takes us to $A(v,i-1)$ with $v\ge t$ and one more matching bit. The last step lands on $E(t)$. This argument does not require the leaf set below a prefix to have power-of-two size.

## 2. Routes inside a block

In each digit choose the least significant aligned $00$ pair. Call its higher vertex the entrance. Let $g_0<\cdots<g_{J-1}$ be these entrances in physical index order within a complete block. They are at most $2L$ apart, and each end of the block is within $L$ of an entrance. The lower vertex in the pair is $g_j-1$.

Put $D=\max(1,\lceil\lg J\rceil)$. At $g_j$ use the spare pointer to $g_{j-1}$ when $j>0$. At $g_j-1$ use the spare pointer to
$$
g_{j-1-D\,2^{j\bmod D}}
$$
when the subscript is nonnegative. Every assignment is to an earlier vertex. Use the predecessor for any unspecified skip. At the very first vertex there are no earlier pointers. If the final block is incomplete, use the prefix of these rules. Even if the last lower vertex has no entrance yet, its own target is determined by the label.

Between entrances this implements the moves $j\mapsto j-1$ and $j\mapsto j-1-D2^{j\bmod D}$ in at most two edges each. For distance $\delta$ in entrance numbers less than $D$, decrement directly. Otherwise write $\delta-D=qD+r$, $0\le r<D$. We have $q<2^D$. In $D$ moves every residue occurs once because either move reduces the index by one modulo $D$. Take the longer move exactly for set bits of $q$. This covers $D+qD$ without passing the destination. Finish with $r$ decrements. The route costs less than $4D$ edges.

To go from any vertex to a lower vertex in the same block, walk by predecessors to the highest entrance in the closed interval, route to its lowest entrance, and walk the rest. With no entrance in the interval just walk. This costs at most
$$
C=4L+4D
$$
even in a partial block, where the spacing argument applies to the conceptual completed block.

For a source in block $u$ and a target in block $t<u$, reach the first vertex of $u$ locally and take one predecessor to $E(u-1)$. If $t=u-1$ we are already at the desired block end. Otherwise descend the tree from there to $E(t)$. Finish locally. The bound is
$$
B+2C+1\le H+9L+8D+1=\lg n+O(1+\lg\lg(n+2)).
$$

## 3. What must be retained

Retain the current block for local jumps and the preceding end. At each tree level $i$ only one further old hash can be needed across a cut of the list. Indeed, each prefix above bit $i$ gives a consecutive interval of labels. Its zero-bit leaves precede its one-bit leaves. The latter all use the same target $A(v,i-1)$ at the end of the zero-bit part. Its lifetime from creation to last use is disjoint from that of the next such target at that level. For $i=0$ the target is the preceding block end $E(v)$ belonging to leaf $v$. These ends are created in leaf order as well. If $w$ is the last leaf using the older level-zero target, its last use is at $(w+1)B$. The next level-zero target has $v\ge w+1$ and is created no earlier than $(w+2)B-1$, strictly later.

More explicitly, $A(v,i-1)$ must be saved for level $i$ exactly when the transition from label $v$ to $v+1$ changes bit $i$ from zero to one without changing any higher bit. One can retain the latest such target until replacing it. For $i=0$ perform the same test when $E(v)$ is appended. A transition beyond the required labels can be ignored. No future append reads a discarded hash. Thus $2B+O(1)$ hashes suffice.

## 4. Constant-time target calculation

Only individual digits need to be decoded. The following details bound the size of the tables as well as the number of word operations.

Write $P=4^s$, $T=3^s$. A digit has **twenty** chunks of $s$ aligned pairs. A chunk is bad if it contains no $00$ pair. There are $T$ bad chunks out of $P$. Store the number $b(q)$ of bad chunks with numeric value strictly below $q$, for $0\le q\le P$. Also tabulate rank and selection among allowed suffixes of four chunks by direct enumeration. These tables take $O(P^4)=O(H)$ words, since $P^4=2^{8s}<256H$.

When the prefix already contains a $00$ pair the remaining rank and selection are ordinary positional arithmetic. Otherwise, with $r$ chunks after the current chunk, the number of valid continuations whose next chunk is strictly below $q$ is
$$
N_r(q)=qP^r-b(q)T^r.
$$
This computes ranks by summing the contributions along the digit. For selection at remaining rank $z$ with $r\ge4$, put $q_0=\lfloor z/P^r\rfloor$. The correct chunk is either $q_0$ or $q_0+1$, since
$$
0\le b(q)T^r/P^r\le \big(3(3/4)^r\big)^s<1.
$$
Test whether $z\ge N_r(q_0+1)$, then subtract $N_r$ at the selected chunk. When four chunks remain use the direct table if still needed. This takes a bounded number of operations independent of $n$. A chunk table also gives the position of a $00$ pair, when present.

Store $R^j$ for $0\le j\le J$. To compute the skip at bit $i$, use division to extract the one radix digit containing that bit. To obtain the left target for a one bit, keep the higher bits in this digit, clear that one and set its lower bits to one. If the result has no $00$ pair, set its lowest pair to $00$. Indeed, in that case the original valid pair lay entirely below the changed bit, so at least two lower bits exist. This gives the largest possible valid completion. Rank the modified digit and fill all less significant radix digits with $R-1$ to obtain $v$. For a local skip, at most one additional digit needs to be decoded to find the target entrance. The inner jump amounts can also be tabulated by $j$.

All quantities including $R^J$ and the index products have $O(H)$ bits. Tables are fixed by capacity with no node or payload data. The bound concerns evaluation of a single pointer. No global table of routes or individual nodes is used.

## 5. Growing without a declared capacity

Keep vertex zero. For each $i\ge0$ use the interval $[2^i,2^{i+1})$ as one epoch, running the construction with local indices and capacity $2^i$. Use the same $H=\max(2,i)$ even for singleton or two-vertex epochs. These are prefixes of a block, with no extra vertices inserted. Keep every global predecessor. At the epoch start $S_i=2^i$ put a skip to $S_{i-1}$ when $i>0$. Within every block of that epoch, give $g_0$ a skip to $S_i$. These two assignments use free slots. In particular $g_0$ never needed a local skip to a preceding entrance. No within-epoch route has to use either change.

A vertex in epoch $i$ can reach $S_i$ in $O(1+\lg(i+2))$ steps. If it is at or above the first entrance of its block, route to that entrance locally and jump. Below the first entrance, either walk to $S_i$ in the first block, or walk to the preceding complete block end in at most $L+1$ steps and use its first entrance. Here all local parameters refer to epoch $i$.

For a target in an earlier epoch $j<i$, follow epoch-start skips to $S_{j+1}$, take one predecessor to the end of epoch $j$, and route inside that epoch. For a source $a$ the total is at most
$$
O(1+\lg(i+2))+(i-j)+j+O(1+\lg(j+2))
=\lg a+O(1+\lg\lg(a+2)).
$$
The path to vertex zero just continues through $S_0$. Same-epoch paths already have this bound. Only the active epoch, its start and the previous start need append storage. No old pointer changes. With a word bit-length operation (equivalently, count leading zeros given the word width), the epoch of a positive index $a$ is $\operatorname{bitlength}(a)-1$. A ceiling logarithm of a positive integer $z$ is $\operatorname{bitlength}(z-1)$, with zero of bit-length zero. For fixed capacity these parameters are computed only at setup. Tables can be generated at each new epoch. Retain them in a public array indexed by epoch for constant-time queries even on older indices, costing $O((1+\lg a)^2)$ public words over the whole prefix and $O(1+\lg a)$ active words. The number of retained hashes is $O(1+\lg a)$.
