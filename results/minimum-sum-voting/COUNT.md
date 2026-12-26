# Exact enumeration of weighted games with two voter types

Freixas and Kurz, [*On minimum integer representations of weighted games*, §5, p. 25, first paragraph and Theorem 5.2](https://arxiv.org/pdf/1103.0868v2#page=25), explicitly ask for an exact formula for $wm(n,2)$. This counts nonisomorphic weighted games on $n$ voters with exactly two voter equivalence classes. The number of shift-minimal winning profiles is unrestricted.

**Formula.** For $n\ge1$, with $\varphi$ Euler's totient,
$$
\boxed{\displaystyle
wm(n,2)=\binom{n+1}{3}
+\frac12\sum_{s=3}^n\varphi(s)\binom{n-s+3}{3}.}
$$

The primitive lattice segments used here also occur in the classical count of threshold functions on rectangular grids by Acketa and Žunić. See [Haukkanen and Merikoski, §1, equation (1), pp. 1–2](https://arxiv.org/pdf/1110.3566v2#page=1). The voting problem orders the two classes by desirability, excludes symmetric outcomes and sums over the possible class sizes. The following proof counts those outcomes directly.

## Fix the ordered type sizes

Let $a$ be the number of stronger voters, $b$ the number of weaker voters, where $a,b\ge1$ and $a+b=n$. The game is determined by its winning profiles on
$$
P=\{0,\ldots,a\}\times\{0,\ldots,b\}.
$$
In any weighted representation one may average over all permutations within the two types. Every winner stays at or above the quota and every loser stays strictly below. In this averaged representation the stronger voters have strictly higher weight, since some swap strictly favors them. If the weaker voters have zero weight, increasing that weight by a sufficiently small positive amount leaves all outcomes unchanged by finiteness. After scaling, the scores are therefore
$$
f_\alpha(i,j)=\alpha i+j,\qquad \alpha>1.
$$
Every nonconstant cut of these scores gives a simple weighted game with at most two types. The cases with just one type are the $n$ ordinary cardinality thresholds. For games with two distinct types any isomorphism must carry stronger voters to stronger voters and weaker voters to weaker voters. Thus for a fixed ordered split each nonsymmetric profile table counts once, and different ordered splits do not overlap.

## Sweep the ratio from just above one

For $\alpha>1$ sufficiently close to $1$, profiles of different cardinalities are still ordered by cardinality, and all scores are distinct. There are $(a+1)(b+1)-1$ nonconstant cuts, including all $n$ cardinality thresholds. This gives exactly $ab$ initial nonsymmetric tables.

The ordering changes only at a reduced rational $\alpha=p/d$ with $1\le d\le a$, $d<p\le b$. At such a crossing, profiles with equal scores form blocks. Within each block consecutive profiles in order of increasing first coordinate differ by exactly $(d,-p)$. Coprimality gives the primitive step, and the rectangle contains every intermediate lattice point along the segment.

The order within each block reverses at the crossing. A block of $k$ points contributes $k-1$ new cuts, one for each internal boundary after reversal. Indeed, each such cut makes a profile with larger first coordinate win while a tied neighbor with smaller first coordinate loses. For every earlier ratio that order was impossible, since the difference of their scores is $d\alpha-p$. Cuts between blocks already occurred, and a cut at the tie itself cannot split a block. This also proves that the new cuts cannot duplicate any earlier symmetric table.

Summing $k-1$ over blocks counts each primitive step in the rectangle once. Its starting profile $(i,j)$ must satisfy $0\le i\le a-d$ and $p\le j\le b$. The contribution is $(a+1-d)(b+1-p)$. Hence the number for this ordered split is
$$
ab+\sum_{\substack{1\le d\le a,\ d<p\le b\\ \gcd(d,p)=1}}
(a+1-d)(b+1-p).
$$

## Sum the ordered splits

The sum of $ab$ over $a+b=n$, $a,b\ge1$, is $\binom{n+1}{3}$. For fixed $d,p$ set $s=d+p$. Write $u=a-d$ and $v=b-p$. The contribution across all admissible splits equals
$$
\sum_{\substack{u,v\ge0\\u+v=n-s}}(u+1)(v+1)=\binom{n-s+3}{3}.
$$
This counts four nonnegative integers of sum $n-s$ by first adding them in pairs. For each $s\ge3$ exactly $\varphi(s)/2$ coprime positive pairs $d,p$ of sum $s$ satisfy $d<p$. Indeed $\gcd(d,p)=\gcd(d,s)$, and swapping the two coordinates has no fixed coprime pair for such $s$. This proves the formula.

## Verification and scope

The independent finite check [count.py](count.py) enumerates monotone profile tables, discards the constants and the one-type games, and tests strict separation between every winning and losing row boundary by cross multiplication. It verifies the ordered-split formula and the totient sum for all $n\le14$. To reproduce, run `python3 -B count.py` in this directory.

This answers the exact two-type counting question. The underlying grid-counting method is classical. The count concerns isomorphism classes of games, irrespective of how many weight representations each game has.
