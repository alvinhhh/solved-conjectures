# The exact mapped asymptotic critical exponent ratio

[Result and references](README.md) · 11 December 2026 · Unrefereed

Eva Foster, Aleksi Saarela and Aleksi Vanhatalo ask for the following supremum in [*Mapped Exponent and Asymptotic Critical Exponent of Words*, Open problem 2, p. 25](https://arxiv.org/pdf/2506.04091v2#page=25).

The exponent of a nonempty finite word is its length divided by its least positive period. A period need not divide the length. For a right-infinite word $w$ let $A(w)$ be the limsup, over lengths tending to infinity, of the largest exponent of a contiguous factor of that length. Fix a source alphabet of size $n\ge2$ and a finite target alphabet with at least two letters. Write $h$ for an injective free monoid morphism, with injectivity required on finite words. Then

$$
\boxed{F(n)=\sup_{w:A(w)<\infty}\frac{\sup_h A(h(w))}{A(w)}=2n-2.}
$$

The source uses $\mathrm{ACE}$ for $A$ and $\mathrm{ACE}_I$ for the inner supremum. The length limsup is taken with the morphism fixed. We prove an upper bound for each word and morphism, then construct ratios approaching it. We make no assertion that the supremum is attained.

The [Lean proof](../../lean/WordAnswer.lean) establishes the same supremum. It uses finite windows for the upper bound and a different sequence of gaps for the lower bound. The [verification notes](README.md#lean-proof) explain the two constructions.

## 1. The upper bound

### A tiling lemma

Let $X$ consist of $n$ nonempty words over an ordered finite alphabet. In a bi-infinite output word mark $q\ge1$ labelled tilings by $X$. Each tiling partitions all integer positions into consecutive copies of tiles in $X$. Tracks may coincide. Encode a tiling by the identity of the covering tile and the offset of each symbol in it, starting with offset zero.

Consider a nonempty closed family of these decorated words invariant under every integer shift. Use the product topology on the finite symbols and tile records. Suppose that

* at each position of each point, at most $c$ tracks have a tile starting there, counted with multiplicity, and
* no output has a periodic right tail.

Then $q\le(n-1)c$.

**Proof.** The family is compact. Take its lexicographically greatest output ray $W$ starting at zero. Also take the greatest such ray $B$ subject to at least one track having a tile starting at zero. The second condition is closed and attainable by shifting. Both greatest rays exist by successively choosing the greatest possible next symbol in nested nonempty compact sets. They may come from different decorated words.

For each used tile $X_i$ let $D_i$ be the greatest ray immediately after an occurrence of this tile in any track. This maximum exists by the same argument. For a fixed offset $s$ in $X_i$, the greatest ray starting at that offset is $X_i[s:]D_i$, where the suffix includes the symbol at $s$. Indeed, the occurrence attaining $D_i$ can be shifted to place the offset at zero.

Now look at a point attaining $W$. **Every** tile $X_i$ covering the symbol at zero has continuation $D_i$, since a larger continuation would give a larger ray from the same offset. If the same tile covered zero at two offsets $s<t$, then $W=X_i[s:t]W$. This makes $W$ periodic, since the intervening word is nonempty. Equal offsets put tile starts at the same position, so each type covers zero on at most $c$ tracks.

Suppose $q>(n-1)c$. Every tile type must then occur at zero. Split each at its unique covering offset as $X_i=L_iR_i$, where $R_i$ includes the symbol at zero. We have

$$
W=R_iD_i,\qquad X_iD_i=L_iW.
$$

In a point realizing $B$ choose a track with a boundary at zero. Let $X_j$ be the tile immediately before it and $X_k$ the one starting there. Then

$$
B\le D_j\le B,\qquad B\le X_kD_k\le B.
$$

In each chain the first inequality follows by using the chosen occurrence, and the second holds because the middle ray is attained at a tile boundary. Consequently $W=R_j B=R_jL_k W$, again impossible since $R_j$ is nonempty. This proves the lemma.

### Long factors and natural cuts

Fix $w,h$ and put $k=\lfloor A(w)\rfloor$, $c=k+1$ and $M=\max_a |h(a)|$. The $n$ images of letters are nonempty and distinct by injectivity. They tile $h(w)$ and we mark their starts as natural cuts.

In a half-open factor interval of period $p$, allow cuts at either endpoint. Choose $r\ge2$ cuts congruent modulo $p$ and list them in order. The image blocks between successive chosen cuts are positive powers of the same length-$p$ word. Thus they commute pairwise. By injectivity the source blocks commute pairwise as well, so they are positive powers of a common word.

For detail, fix the first source block $v$. Every nonempty word commuting with $v$ prefixes $v^\omega$, by commuting it past sufficiently many copies. Choose a shortest nonempty word among **all** words commuting with $v$. It prefixes every other such word. Cancelling this prefix leaves a word still commuting with $v$. Iteration proves the assertion.

The concatenated source factor has exponent at least $r-1$ and length at least $(r-1)p/M$. Two consequences follow.

1. Arbitrarily long image factors of bounded period are impossible. The number of cuts would tend to infinity, so one residue would support arbitrarily many of them. This contradicts finite $A(w)$.
2. For every sufficiently large $p$, each residue contains at most $c$ cuts. Otherwise $c+1$ cuts would give arbitrarily long source factors of exponent at least $c>A(w)$.

### Passing to two-sided tilings

Put $b=(n-1)c$. If $A(h(w))>b$, choose $0<\delta<1$ with $b+\delta<A(h(w))$. Take image factors of lengths tending to infinity with least periods $p$ and lengths at least $(b+\delta)p$. The first consequence forces $p\to\infty$.

At offsets $0,p,\ldots,bp$ in each factor, take the $b+1$ identical windows of length $\lfloor\delta p\rfloor$. On every window retain the actual tiling, including tile identities and offsets for fragments at the ends. At a given relative coordinate the marked cuts are distinct absolute cuts of one residue, so at most $c$ tracks have a boundary there for all sufficiently large $p$.

Center these decorated windows. Pass to a subsequence constant on each fixed central interval by diagonal extraction. This gives one bi-infinite output with $b+1$ tilings. Validity of the tile records and the boundary multiplicity bound depend on finitely many adjacent coordinates, so they hold both in this limit and throughout the closure of its two-sided shift orbit.

Every finite output factor in this closure occurs in $h(w)$, first by the definition of closure and then by stabilization on finite intervals. A periodic right tail would therefore give arbitrarily long image factors with a fixed period. This is excluded above. The tiling lemma now gives $b+1\le(n-1)c=b$, a contradiction.

We have proved

$$
 A(h(w))\le (n-1)(\lfloor A(w)\rfloor+1).
$$

Since $A(w)\ge1$, taking the two suprema gives $F(n)\le2(n-1)$.

## 2. The lower bound

### Code and stages

Put $d=n-1\ge1$. Choose an integer $K\ge3$ and set $T=K^3$. Write $B=b^T$ for a block of the output letter $b$. Use the following morphism into a binary alphabet, which embeds into any allowed target.

$$
h(x)=a,\qquad h(z)=B^d,\qquad
h(y_i)=B^i a^T B^{d-i}\quad(1\le i<d).
$$

This is a prefix code. The initial $a$ distinguishes $x$, and the different initial runs of $b$ distinguish all other images before or at the end of the shorter image. When $d=1$ there are no $y_i$.

Take a binary infinite word $u$ with $A(u)=1$ by [Cassaigne, Theorem 2.4](https://www.numdam.org/article/ITA_2008__42_4_701_0.pdf#page=4), also [Theorem 3.12 in the question paper](https://arxiv.org/pdf/2506.04091v2#page=16). Use two partitions of this same word $u=U_1 U_2\cdots=V_1 V_2\cdots$ with $|U_j|=j$ and $|V_j|=Kj$ for $j\ge1$. For a bit $e$ define $C_N(e)=B^d a^T B^{d(N+e)}$ and extend by concatenation. Set

$$
P_j=C_{K^2}(U_j),\qquad Q_j=C_1(V_j).
$$

Let $D_0=B$ if $d>1$, and let $D_0$ be empty if $d=1$. Form the output stage

$$
S_j=(D_0 P_j Q_j)^{2d-1}D_0 P_j .
$$

To decode it, count all $B$ blocks cumulatively from the stage origin, ignoring $a$ letters, and group consecutive blocks in batches of $d$. The total number of blocks is divisible by $d$, since the extra blocks from $D_0$ number $2d$ or zero. Consecutive $a^T$ runs have at least $2d$ intervening blocks, so a batch has at most one run in its interior. An internal run after $i$ blocks gives a single $y_i$. An uninterrupted batch gives $z$. A run between batches gives $x^T$. This constructs a decoding, unique by the prefix property. Let $w$ be the concatenation of the decoded stages.

With $H_j=|D_0P_jQ_j|$, stage $S_j$ has period $H_j$ and length $2dH_j-|Q_j|$. As $|P_j|\ge TdK^2j$ and $|Q_j|\le T(3d+1)Kj$, these growing factors give

$$
A(h(w))\ge 2d-\frac{3d+1}{dK}.
$$

### Markers and gaps in the source

Call the letters $y_i$ and the maximal runs $x^T$ the **markers**. Each corresponds to a bit by its output run $a^T$. Assign it to the $P_j$ or $Q_j$ block producing the bit, even when the boundary between blocks falls inside a tile. Number the copies of $D_0P_j$ from $1$ to $2d$. In copy $r$ the phase of every marker in $P_j$ and its following $Q_j$, if present, is $i=r\bmod d$. Phase zero means $x^T$. In particular, just one $Q_j$ has phase zero, in copy $d$.

The following gap formula includes changes of phase and of stage. If $e$ is the bit of a marker with phase $i$ and parameter $N$, put $\epsilon=1$ if an extra $B$ from $D_0$ intervenes before the next run, and zero otherwise. The next phase is $i'=(i+\epsilon)\bmod d$. There are $d(N+e+1)+\epsilon$ intervening $B$ blocks. The marker on the left consumes $d-i$ of them if $i>0$, and zero otherwise. The marker on the right consumes $i'$. Dividing the remainder by $d$, the intervening number of $z$ letters is

$$
 g=N+e+\mathbf{1}_{i=0}+\left\lfloor\frac{i+\epsilon}{d}\right\rfloor.
$$

Thus $1\le g\le K^2+2$. Partition $w$ into cells consisting of a marker and its outgoing gap, preceded by an initial $z$. Each cell has length at most $D=T+K^2+4$. In a block of type $Q$ and nonzero phase each cell has length at most four, including the last cell.

### Bounding matches in the source

Let $R(p)$ be the greatest length of a match in $u$ at any positive separation at most $p$, allowing zero length. This is finite and $R(p)=o(p)$. A match of length $m$ at distance $q$ gives a factor of length $m+q$ with period $q$, even for overlapping matches. Unbounded matches at bounded separation, or matches of length at least $\eta p$ for some fixed $\eta>0$ along unbounded $p$ with $q\le p$, contradict $A(u)=1$.

Consider two equal intervals of length $m$ in $w$ at positive separation $p$. Retain the markers whose entire marker and immediate $z$ neighbors on both sides are visible in each interval. Translation identifies these lists exactly. Charge each retained marker its cell. At most $4D$ extra letters suffice to cover the whole interval, counting the initial prefix, two possible partially intersected cells and a possible marker at the left endpoint without its preceding $z$.

**A match meets at most five stages.** Call a link short when it joins two consecutive phase-zero markers separated by two or three $z$ letters. For $d>1$ the only maximal nonempty strings of short links are internal to the phase-zero $Q_j$ of each stage. Each has $Kj-1$ links. The preceding $P_j$ ends with a large gap, and the following copy has nonzero phase. For $d=1$ the last link from $Q_j$ to the second $P_j$ is short as well, giving $Kj$ links. Every outgoing $P$ gap is large in this case. In either case the length identifies the stage and there is just one such string there. Four full stages inside a match would put one entire string, together with the witnesses to nonextension on both ends, strictly inside it. A witness may lie in the next stage. Translation would have to take that string to itself, contradicting $p>0$. This leaves at most three full stages and two end stages.

Split the two marker lists together at every change of block in either list. Each stage has $4d-1$ blocks, so there are at most $40d$ pieces. A singleton costs at most $D$. In a piece with $s\ge2$ markers, the phase agrees by marker identity. The internal gap formula with $\epsilon=0$ gives disjoint ranges for $P$ and $Q$, so the types agree, as do the first $s-1$ bits of the two pieces. Use the partition of $u$ corresponding to their common type.

We first record a separation estimate. Distinct copies in the same stage and phase have indices $r,r+d$. For $P$ one has $r\le d$ and for $Q$ one has $r<d$. Thus the entire phase-zero $Q_j$ in copy $d$ lies between the matched starts. It contains $Kj$ markers of length $T$, so $p\ge TKj$ even if the offsets in the chunks differ.

* **Distinct starting indices in $u$.** Their absolute difference is at most $p$. In the same copy count the intervening marker starts, including the earlier start. Across stages count the tail of the earlier chunk starting with the earlier marker, one full chunk of this type per intermediate stage, and the prefix before the later marker. These disjoint counts equal the difference of indices and all counted starts lie in a half-open interval of length $p$. In distinct copies of the same stage the difference is at most $Kj\le p$ by the separation estimate. Thus $s\le R(p)+1$.
* **Equal starting indices in $u$.** These must be distinct copies of the same chunk in the same stage. A $P$ piece costs at most $jD\le5p/K$, since $p\ge TKj$ and $D\le5T$. A $Q$ piece has nonzero phase since the second phase-zero copy is missing. It costs at most $4Kj\le5p/K$.

Combining the estimates,

$$
m\le 4D+40d\left[D(R(p)+1)+5p/K\right].
$$

For a factor of length $L$ with least period $p$, set $m=L-p$. The inequality forces $p\to\infty$ as $L\to\infty$. Dividing by $p$ and taking a limsup at fixed $d,K$ gives $A(w)\le1+200d/K$. In particular $w$ is admissible. Together with the output estimate this gives

$$
F(n)\ge\frac{2d-(3d+1)/(dK)}{1+200d/K}.
$$

Letting $K$ tend to infinity yields $F(n)\ge2d$. This proves the exact formula.
