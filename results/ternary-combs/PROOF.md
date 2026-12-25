# Ternary decorations on comb words

In [§5 of *A Combinatorial Realisation of a Gamma-Ratio Sequence*](https://arxiv.org/pdf/2612.38078v1#page=20), Oshima, Otsuki and Murakami ask for a structural explanation of a divisibility property of their trees or an alternative combinatorial model that exhibits it. We give the latter. Our objects are words on position-dependent alphabets with independent ternary decorations. We obtain them by extracting a permutation from a linear extension of a comb.

**Theorem.** For each $n\ge 0$ the words defined below are counted by $a_n$ of [A347855](https://oeis.org/A347855). If $3\nmid n$, the group $(\mathbb Z/3\mathbb Z)^n$ acts freely by rotating individual decorations. More generally the construction exhibits exactly $v_3(a_n)$ independent ternary positions.

The arithmetic divisibility is known. We use the formula from equation (30) of the paper,

$$
a_n=\frac{3^n(4n)!}{(2n)!\, n!\prod_{k=1}^n(n+3k)}.
$$

## 1. Two lists of choices

Begin with $n$ labelled vertices in a fixed linear order. At stage $j=0,\ldots,n-1$, insert two new distinguishable leaves in succession, each anywhere in the order, then append a new parent. The parent is above the two leaves and the previous chain maximum, when present. Give the parent one of three colors. This produces exactly the colored linear extensions of the resulting comb. Each stage ends with its new maximum. Removing the vertices of the last stage in reverse insertion order therefore recovers their slots and leaves the preceding extension.

Record slot numbers starting at zero, in reverse insertion order. A digit of radix $r$ can take any value in $\{0,\ldots,r-1\}$. The free slots have list of radices

$$
B=(n+3j+2,\ n+3j+1)_{j=n-1,\ldots,0}.
$$

For the second list take $A=(2n,2n-1,\ldots,1)$. Its digits encode a permutation of $2n$ labels by choosing the indicated remaining label in increasing order at each step. Empty lists have one word.

## 2. Sorting a list of radices

For any positive integer $r$ write $r=3^{e(r)}r^*$ with $3\nmid r^*$. For a list $L$, let $L^*$ denote the list of these stripped radices. On any list of positive radices perform insertion sort with the comparison

$$
(a,b)\longmapsto(\operatorname{lcm}(a,b),\gcd(a,b)).
$$

Precisely, sort the suffix recursively, then insert the head from the left by emitting the least common multiple at each comparison and carrying the greatest common divisor to the next comparison. Emit the last carry.

For every prime power $q$, the flags indicating divisibility by $q$ undergo ordinary descending insertion sort. Each comparison puts the larger flag first and the smaller one second. Thus the number of multiples is preserved and they form a prefix. In particular, every entry of the output divides its predecessor.

This procedure also acts reversibly on digits. On the $a$-by-$b$ grid, shift both coordinates forward by one cyclically. Each cycle has length $l=\operatorname{lcm}(a,b)$. With $g=\gcd(a,b)$, the difference $d=(y-x)\bmod g$ is constant along a cycle. The $g$ starting points $(0,d)$ for $0\le d<g$ have distinct differences and their cycles together have $gl=ab$ points. Replace a digit pair $(x,y)$ by $(u,d)$ where $u$ is the number of shifts from $(0,d)$ in the range $0\le u<l$. Its inverse is

$$
(u,d)\longmapsto (u\bmod a,(u+d)\bmod b).
$$

The list of comparisons depends only on the radices, so inversion can follow it backwards.

## 3. The alphabets

Let $B'$ and $A'$ be the sorted lists obtained from $B^*$ and $A^*$ respectively. We show $A'_i\mid B'_i$ for every $i$.

The required counting estimate is [Lemma 23 of Oshima, Otsuki and Murakami](https://arxiv.org/pdf/2612.38078v1#page=21). Here is a spacing proof. For $d>0$ let

$$
f=\lfloor 4n/d\rfloor,\qquad m=\lfloor n/d\rfloor,\qquad a=\lfloor 2n/d\rfloor .
$$

The list $B$ contains the integers strictly above $n$ through $4n$ except the $n$ forced positions $n+3k$, $1\le k\le n$. Of the $f-m$ multiples of $d$ in this range, suppose $N$ are forced. If $3\nmid d$, their quotients by $d$ lie in one residue class modulo three. Thus $3N\le f-m+2$. Since $f\ge 2a$ and $a\ge 2m$, we have $2(f-m)\ge 3a$, giving $3N\le 3(f-m-a)+2$. Integrality yields $f-m-N\ge a$. The same conclusion holds when $3\mid d$ and $3\nmid n$, since then $N=0$.

Consequently every power of a prime other than three divides at least as many entries of $B$ as of $A$. Stripping leaves all these counts unchanged, and no stripped entry has a factor three. The prefix property of the sorted flags now gives the claimed termwise divisibility.

Define

$$
c_i=B'_i/A'_i,\quad
D=\sum_{r\in A} e(r),\quad S=\sum_{r\in B}e(r),\quad t=n+S-D.
$$

All $c_i$ are positive and prime to three. Legendre's formula gives $D=\sum_{j\ge 1}\lfloor 2n/3^j\rfloor\le n$, so $t\ge0$. Our objects are the words

$$
(z_1,\ldots,z_t\,;\,w_1,\ldots,w_{2n}),\qquad
z_j\in\mathbb Z/3\mathbb Z,\quad 0\le w_i<c_i.
$$

These alphabets are computed from the individual slots without using $a_n$.

## 4. Extracting the permutation

For a colored extension, place its $n$ colors in stage order at the front of a string of trits. For each $B$ digit $x$ of radix $r$, in list order, write $x=h r^*+u$ with $0\le u<r^*$. Append the $e(r)$ base-three digits of $h$, most significant first, including leading zeros. Retain $u$. We now have $n+S$ trits and a word of radices $B^*$.

Sort the retained digits by the reversible comparisons of §2. At position $i$, divide the resulting digit by $A'_i$. Its quotient is $w_i$ and the remainder is a digit of radix $A'_i$. Undo the sorting for $A^*$ on the remainders. Reserve the **last** $D$ trits of the string. In order along $A$, take the next $e(r)$ trits from this reserved suffix for each radix $r$. These give the high part $h$ to join to the low part $u$ as $h r^*+u$. The resulting $A$ digits give the permutation. The $t$ trits left in the string and the quotient digits give our word.

Conversely, split the permutation digits into high trits and low digits. Append the high trits in list order after the given $t$ trits. Sort the low digits along $A^*$, and at each position add $w_i A'_i$ to the sorted digit. This recovers the $B'$ word. Undo its sorting. The first $n$ trits are the parent colors, and the rest restore the high parts along $B$. Recover the extension by performing the insertions. Every step is inverse to the corresponding step above.

Thus the colored extensions are in bijection with pairs consisting of a permutation and one of our words. With $\mathcal W_n$ the set of words,

$$
(2n)!\,|\mathcal W_n|
=3^n\prod_{r\in B}r
=\frac{3^n(4n)!}{n!\prod_{k=1}^{n}(n+3k)}.
$$

This proves the cardinality claim.

There is also a description entirely in terms of the colored comb. Keep just those colored extensions for which the reserved suffix consists of zeros and each sorted slot digit at position $i$ is a multiple of $A'_i$. These conditions specify exactly the identity permutation. Indeed the sorted remainder digits and all the high parts must vanish, and every comparison carries the zero pair to the zero pair in both directions. By the bijection each word has one such representative.

## 5. Orbits

If $3\nmid n$, apply the last case of the spacing argument in §3 to each $d=3^j$, $j\ge1$. Summing the counts gives $S\ge D$, so $t\ge n$. In particular the reserved suffix misses every original parent color. In the comb description we can recolor every parent independently without changing the underlying extension or the two conditions just imposed.

In word coordinates, add any vector in $(\mathbb Z/3\mathbb Z)^n$ to the first $n$ ternary coordinates, leaving the others and the $w_i$ unchanged. Each word has trivial stabilizer, and the orbits are precisely the sets obtained by fixing everything after the first $n$ trits.

For every $n$, rotating all $t$ positions gives orbits of size $3^t$. There are $\prod_i c_i$ orbits, prime to three. Hence $v_3(a_n)=t$. For $3\mid n$, no entry of $B$ is divisible by three, so $t=n-D$ in that case. At $n=0$ the unique word is empty.

For example, at $n=2$ the lists are $B=(7,6,4,3)$ and $A=(4,3,2,1)$. Stripping and sorting give $B'=(28,2,1,1)$ and $A'=(4,2,1,1)$. There are $2+2-1=3$ trits and one nontrivial alphabet of size seven. This gives $189$ words in $21$ orbits of size nine for the first two rotations.
