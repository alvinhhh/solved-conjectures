# Last letters, descents and weakly symmetric peaks

[Baril, González and Ramírez](https://doi.org/10.1007/s11786-023-00576-5) ask in [§4.7](https://jl.baril.u-bourgogne.fr/BGR.pdf#page=10) for an explicit bijection relating the last symbol of a 120-avoiding Catalan word to weakly symmetric peaks of a non-decreasing Dyck path. They describe a relation between the arrays. To make the indexing precise, the peak count includes one additional peak. Using identical indices would fail at size one. The word 0 ends in 0, while the path $UD$ has one weakly symmetric peak. The indexing below agrees with the shift in [Elizalde, Flórez and Ramírez, §4.2, Theorems 4.4–4.5](https://doi.org/10.26493/1855-3974.2478.d1b).

**Theorem.** For $n\ge1$ and $k,d\ge0$ there is a bijection from length-$n$ Catalan words avoiding 120, ending in $k$ and having $d$ descents, to non-decreasing Dyck paths of semilength $n$ with $k+1$ weakly symmetric peaks and $d$ peaks that are not weakly symmetric. In particular the joint count is
$$
 \binom{k+d}{d}\binom{n-1}{k+2d}.
$$
Take $\binom{u}{v}=0$ for nonnegative indices with $v>u$. We count every weakly symmetric peak, including the final one. Equivalently the final symbol counts the weakly symmetric peaks strictly before the last peak. The complement of weak symmetry is used here because an asymmetric last peak can itself be weakly symmetric.

## Decomposing the words

A nonempty Catalan word consists of nonnegative integers, begins with zero and has upward steps of size at most one. An occurrence of 120 is a subsequence $a,b,c$ with $c<a<b$ at arbitrary increasing positions. In the first-return decomposition $0u^+v$, the plus sign raises every letter by one. If $v$ is nonempty and $u$ contains a positive letter, there is a 1 followed by a 2 before the first zero of $v$, giving 120. Conversely, in $01^h v$ any crossing occurrence must start with a prefix 1, then use a letter at least 2 and a later 0 in $v$. The first of those two letters has a 1 before it inside $v$, producing an internal occurrence.

Thus 0 is the base case and each longer 120-avoider is built uniquely from a shorter nonempty 120-avoider $w$ by one of these operations.

| Operation | Word | Length increase | Last-symbol increase | New descents |
|---|---|---:|---:|---:|
| $E$ | $0w$ | 1 | 0 | 0 |
| $W$ | $0w^+$ | 1 | 1 | 0 |
| $R_h$, $h\ge1$ | $01^h w$ | $1+h$ | 0 | 1 |

Record these operations from outside to inside, omitting the final 0. In the third row the first symbol of $w$ is 0, so the new descent is exactly the one following the last 1.

## Reading the path

A Dyck path has up-steps $U$ and down-steps $D$, stays at nonnegative height and ends at zero. Write its consecutive maximal runs as $U^{a_i}D^{b_i}$ for $i=1,\ldots,p$, with every $a_i,b_i$ positive. Non-decreasing means that the heights of the valleys are weakly increasing. This is precisely $a_i\ge b_i$ for $i<p$, with the first such inequality coming from nonnegativity. Together with equality of the two totals these conditions also suffice for a Dyck path, since each down-run reaches its lowest point at its end. A peak is weakly symmetric when its maximal centered pyramid is not immediately preceded by $U$, equivalently $a_i\le b_i$. This holds at the last peak automatically and at any earlier peak exactly when $a_i=b_i$.

Split the operation list into blocks $E^t W$ or $E^t R_h$, followed by a final $E^s$, allowing all exponents of $E$ to be zero. For a $W$ block put $h=0$. Read each nonfinal block as
$$
 U^{1+t+h}D^{1+t}
$$
and read the final block as $U^{1+s}D^{1+s+H}$, where $H$ is the sum of all earlier $h$. The construction has precisely the required valleys and returns to zero. The sum of the up-run lengths is the length of the source word, counting the base letter at the last peak.

For the inverse, each nonfinal peak gives $t=b_i-1$ and $h=a_i-b_i$. Use $W$ for zero $h$ and $R_h$ otherwise. The last peak gives $s=a_p-1$. Its down-run is forced by the return to zero. Applying the recovered operations from right to left to the word 0 inverts the construction. The table shows that $W$ occurs $k$ times and $R_h$ occurs $d$ times. This proves the two statistics simultaneously.

For example, $001101$ has code $E,R_2,W$. It gives $U^4D^2\,UD\,UD^3$ with two weakly symmetric peaks and one other peak. Its last letter is 1 and it has one descent. An all-zero word of length $n$ gives the single pyramid $U^nD^n$.

Finally order the $k$ symbols $W$ and $d$ symbols $R$ in $\binom{k+d}{d}$ ways. Choose the $k+d+1$ positive numbers $1+t$ (including $1+s$ at the end) and the $d$ positive increments $h$ in their prescribed order. They form a positive composition of $n$ into $k+2d+1$ parts, giving the other factor. The formula vanishes automatically for infeasible indices.


## Reading the positions

In the word, the block $E^tR_h$ prepends $0^{1+t}1^h$ to a word starting in 0. It creates one descent after exactly $1+t+h$ letters. The block $E^tW$ contributes $1+t$ letters before a raised copy of the remainder and creates no descent. The final $E^s$ with its base 0 is constant. Consequently the descent positions of the word, numbered by the larger letter starting at position 1, are exactly
$$
 \left\{a_1+\cdots+a_i : a_i>b_i\right\}.
$$
Indeed the positions of all later descents shift by the length of the prefix just added, equal to the length of the new up-run.

The same path also describes the 101-avoiding partner under [the first-return bijection](PROOF.md). At height $i-1$, its number of letters is $a_i$ and its number of descent bottoms is $\mathbf1_{\{a_i>b_i\}}$. For instance, the partner of 001101 is 001200. Its three level counts are 4, 1, 1 and its only descent ends at zero.

## Relation to other enumerations

For ordinary symmetric peaks the two run lengths must be equal. In the notation here, when $d=0$ all $k+1$ peaks are symmetric. Otherwise the last peak is weakly symmetric but asymmetric, giving $k$ symmetric and $d+1$ asymmetric peaks. Thus the counts above also follow from the ordinary symmetric/asymmetric peak enumeration of [Elizalde, Flórez and Ramírez, Theorem 2.1](https://amc-journal.eu/index.php/amc/article/download/2478/1701#page=4). Our point is the direct correspondence with the words and their statistics.

[Blecher, Knopfmacher, Manes and Tasoulas, §§1–2](https://www.sciencedirect.com/science/article/pii/S0012365X26004589) treat local peaks and valleys in unrestricted words. Their standard encoding reads the heights reached at up-steps in a positive alphabet. On the word 010, written 121 in that alphabet, it gives $UUDDUD$, with two weakly symmetric peaks. Our construction gives $UUDUDD$, with one. The two maps are distinct.
