# Catalan words avoiding 102 or 201 with prescribed content and descent bottoms

A nonempty Catalan word consists of nonnegative integers, starts at zero and rises by at most one at each step. We include the empty word. The forbidden patterns are classical subsequences of three letters, with relative rank starting at zero. A descent bottom is the letter on the right of a strict decrease in adjacent positions.

[Baril, Kirgizov and Vajnovszki, §4](https://kirgizov.link/publications/bkv.pdf#page=15) ask for a constructive explanation of the descent equidistribution of 102 and 201. There is a bijection preserving, simultaneously, the ordered list of lengths of runs of **each letter** and the number of descents to each letter. Here a run is a maximal block of identical letters. The map consequently preserves length, content, maximum on nonempty words, and the number of equal adjacent pairs. The reduced-word step below corrects the parity case of an earlier construction. The last section explains the relation.

## The product formula

For a nonempty word of maximum $m$, let $a_i$ be the number of occurrences of $i$, and $d_i$ the number of descents with bottom $i$. Given arbitrary positive integers $a_0,\ldots,a_m$ and nonnegative integers $d_0,\ldots,d_{m-1}$, put $d_{-1}=d_m=0$. In either avoidance class the exact count is
$$
 \boxed{\displaystyle\prod_{i=0}^{m}
 \binom{a_i-1+\mathbf 1_{\{d_{i-1}>0\}}}{d_{i-1}+d_i}}.                  \tag{1}
$$
A binomial coefficient vanishes if its lower index exceeds its upper index. The case $m=0$ gives the unique all-zero word of length $a_0$. There is one empty word in each class.

## First returns without equal neighbors

Replacing every run by a single letter gives a reduced word. This preserves the Catalan condition, the descent bottoms, and avoidance of either pattern. Indeed, the three letters of an occurrence are distinct, so it uses three distinct runs. Every arbitrary positive expansion of the runs reverses this reduction and retains these properties.

Write $u^+$ for increasing every letter by one. In a reduced word of length at least two, the first-return decomposition $0u^+v$ has $u$ nonempty, and $v$ is either empty or begins at the next zero. Both parts $u,v$ are reduced Catalan words. We use the first-return criteria of [Theorem 7 of the original paper](https://kirgizov.link/publications/bkv.pdf#page=7).

* In the 102 class, $u$ avoids 102 and $v$ must be binary. The first 1 of $u^+$, the first zero of $v$ and any 2 in $v$ would be forbidden. A binary suffix creates no crossing 102 because its largest letter is at most the smallest positive prefix letter. Therefore the form is uniquely
$$
  0u^+ (01)^q 0^r,\qquad q\ge0,\quad r\in\{0,1\}.
$$
* In the 201 class, whenever $u$ contains a positive letter, $v$ can only be empty or a single zero. Otherwise a 2 in $u^+$ and a 0 followed by 1 in $v$ give a forbidden triple. If $u=0$, the prefix 01 may precede any reduced nonempty 201-avoider beginning with zero. Thus the unique form is
$$
 (01)^q 0u^+ 0^r,\qquad q\ge0,\quad r\in\{0,1\},
$$
where $u$ is a nonempty reduced 201-avoider. To find it, remove an initial 01 as long as the next two letters are also 01. This removes precisely the $q$ displayed pairs. The remaining word either begins 012 or is 01 or 010. In the first case its first-return left part has a positive letter. In the other two cases $u=0$. Conversely no removed prefix can start a 201, and a terminal zero cannot finish one.

Map the first form to the second, keeping $q,r$ and mapping $u$ recursively. The empty word and 0 are fixed. Each recursive step decreases the length, and uniqueness supplies the inverse. Each form adds $1+q+r$ zeros and $q$ ones to $u^+$. Both create $q+r$ new descents to zero, while raising every old bottom by one. This proves the asserted statistics on reduced words. Finally expand the $j$th occurrence of $i$ in the new reduced word to the length of the $j$th run of $i$ in the source. The inverse uses the same rule.

For example the reduced word 012010 maps to 010120. Both have three zeros, two ones, one two and two descents to zero. The map need not preserve descent positions.

## Counting the run lengths

For a reduced word of maximum $m$ there are $m$ recursive levels and an innermost 0. Index levels from the outside by $i=0,\ldots,m-1$. At level $i$ the formula for new descents forces $q_i=d_i-r_i$. Thus $r_i$ can be 0 or 1 independently when $d_i>0$ and must be 0 otherwise. Every such choice yields one reduced word of each class by the unique forms above.

Put $r_{-1}=0$. The number of occurrences of $i$ in the reduced word is
$$
 R_i=1+d_i+d_{i-1}-r_{i-1}.
$$
Indeed, after the shifts it receives the zeros at its own level (one innermost zero for $i=m$) and the ones from the preceding level. To attain content $a_i$, assign the lengths of these runs by a positive composition, in $\binom{a_i-1}{R_i-1}$ ways. Each $r_{i-1}$ occurs in just this factor. Summing over its two possible values when $d_{i-1}>0$ gives (1) by Pascal's identity.

In particular, put $D=\sum_i d_i$ and $c=\#\{i:d_i>0\}$. The reduced length is $m+1+2D-\sum r_i$. At length $n\ge1$, ignoring content and composing $n$ into the run lengths gives
$$
 \sum_{j=0}^c\binom cj\binom{n-1}{m+2D-j}
 =\binom{n+c-1}{m+2D}.
$$

## Related construction

The reduced-word map is a parity correction of the auxiliary 213/312 map of [Baril, Mansour, Ramírez and Shattuck, p. 27](https://cdm.ucalgary.ca/article/download/79692/59351/286028#page=9), in their one-based notation. They also use contraction and positive expansion for patterns of distinct letters in [Remark 1.1](https://cdm.ucalgary.ca/article/download/79692/59351/286028#page=4).

To compare the rules, write an input that returns to its minimum as $1\alpha1\beta$. Keep their $1g(\alpha)1$ when $\beta$ is empty. When $\beta$ is nonempty, the printed $1\beta1g(\alpha)$ works if $\beta$ ends in 2. If it ends in 1, this rule places two 1s next to each other. For example, 12121 gives 12112, which is no longer reduced and has lost a descent. In this last case use $1\beta g(\alpha)1$ instead, which sends 12121 to itself. In both nonempty cases the front block now consists exactly of the complete alternating pairs of the suffix, as in the construction above. This comparison concerns only the auxiliary map. We make no assertion about the subsequent length-four arguments.

[The checker](verify.py) tests both inverses, ordered run lengths and the coefficient formula on all Catalan words through length ten using direct subsequence comparisons. In the profile enumeration one can restrict to $0\le d_i\le\min(a_i-1,a_{i+1})$. Every descent to $i$ needs a copy of $i$ after the first one, and each following excursion above $i$ must pass through $i+1$ again before it can supply another such descent. The same bounds are necessary for (1) to be nonzero, by the factors for $i$ and $i+1$.
