# Which switches can lower affine rank?

[Question and verification](README.md) · [First tiling](PROOF.md) · [Second tiling](THEOREM2.md) · [Sharp kernel bound](TRADEOFF.md)

In [Remark 1, p. 2](https://arxiv.org/pdf/2207.00105v2#page=2), Krotov asks about several constructions of perfect codes. We prove that **no equivalence lowers the rank** of either the codes obtained directly by Schönheim's construction from a linear seed or the all-rank family of Phelps and Villanueva (2002). Two different arguments apply. The first recovers linearity of the function used in a construction. The second only needs a lower bound on the number of words retained from the linear code.

Let $F=\mathbb F_q$ and let $J$ be a finite set of positions. Write $\rho(C)$ for the dimension of the affine span of a nonempty $C\subseteq F^J$. We call $C$ rank-minimal if $\rho(gC)\ge\rho(C)$ for every coordinate permutation followed by independent permutations of the alphabet at each position. Coordinate permutations are linear and can be put last by reindexing the alphabet permutations. Translating the image preserves affine dimension. Thus, where convenient, we may assume that every symbol permutation fixes zero. Over two or three letters all symbol permutations are affine, so they preserve rank.

## 1. A recursion with arbitrary parity correction

Let $|J|\ge 2$, $0\in B\subseteq F^J$, and $f:B\to F$ satisfy $f(0)=0$. For each $b\in B$ and freely chosen $x\in F^{J\times F^\times}$ form the word $(x,y,z)$ where

$$
y_j=b_j+\sum_{a\ne 0}x_{j,a},
\qquad z=f(b)+\sum_{j,a\ne 0}a x_{j,a}.
$$

Here and below the double sum ranges over all positions $j$ and all nonzero $a$. This is the construction on [p. 25 of Schönheim (1968)](https://doi.org/10.1016/S0019-9958(68)90167-8), with the free coordinates indexed by their coefficients. The paper takes a linear perfect seed and examines linearity of the resulting code. We allow an arbitrary rank-minimal seed.

**Theorem.** If $B$ is rank-minimal, then so is the set $C$ of these words.

**Proof.** Put $d=(q-1)|J|$ and $b_0=\rho(B)$. Zero belongs to $C$. The invertible linear change subtracting the displayed sums from $y$ and $z$ turns $C$ into the product of $F^d$ with the graph of $f$. Its rank is $d+b_0$ when $f$ is the restriction of a linear form, and $d+b_0+1$ otherwise. Indeed the span of the graph projects onto the span of $B$, and the kernel of that projection is either the last axis or zero. In the latter case the last coordinate is linear on the projection and extends to a linear form on the whole space.

Let $u_{j,a},v_j,g$ denote zero-fixing permutations on the free coordinates, the $y$ coordinates and $z$, respectively. The projection of the new span onto the first two groups has dimension at least $d+b_0$. It projects onto all $d$ free coordinates. The kernel of this last projection contains the span of $(0,v(b))$ for $b\in B$, of dimension at least $b_0$ by hypothesis.

If the new span contains the last axis, this proves the assertion. Otherwise the transformed last symbol is a linear function of the transformed first two groups, so for some coefficients $A_{j,a},B_j$,

$$
g(z)=\sum_{j,a\ne0} A_{j,a}u_{j,a}(x_{j,a})+\sum_j B_j v_j(y_j).
$$

With $b=0$ and just one free entry $x_{j,a}=t$, this gives

$$
g(at)=A_{j,a}u_{j,a}(t)+B_jv_j(t). \tag{1}
$$

Use two distinct positions $j$ and $i$, coefficient $1$ at each, and entries $t$ and $w$. The right side splits into the two single-entry expressions, hence $g(t+w)=g(t)+g(w)$.

If $B_j=0$ put $c_j=0$. Otherwise choose $c_j=g^{-1}(B_jv_j(1))$, which is nonzero. In (1) with $a=c_j,t=1$ we get $A_{j,c_j}=0$ since $u_{j,c_j}(1)\ne0$. For every $t$ we therefore have $B_jv_j(t)=g(c_jt)$, also true when $B_j=0$. Taking $x=0$ and using additivity gives

$$
g(f(b))=\sum_jg(c_jb_j)=g\left(\sum_j c_j b_j\right).
$$

Injectivity recovers a linear form for $f$. The original rank was exactly $d+b_0$, which proves the remaining case. $\square$

A linear seed is rank-minimal by counting points in an affine space. This proves the assertion for Schönheim's linear seeds, including the nonlinear outputs, and the conclusion propagates through successive direct applications of the recursion. The proof uses no assumption of perfectness. For a perfect seed the recursion does preserve perfectness. A difference in $b$ forces changes in at least three distinct groups $(x_{j,*},y_j)$. For equal seeds a single changed free entry also changes its sum and parity. Two changed free entries can avoid changing a sum only if they cancel in one group, in which case their different coefficients force a parity change. Thus the minimum distance is at least three. At length $q|J|+1$ the ball size is $q(1+(q-1)|J|)$, so the $q^d|B|$ balls fill the space.

**Why the seed hypothesis matters.** Take $F=\mathbb F_4$, $\omega^2=\omega+1$, and the Hamming code

$$
H=\{(a+b+c,a,b,c,a+\omega b+\omega^2c):a,b,c\in F\}.
$$

Its two defining equations have five pairwise nonproportional columns. Square its first symbol to obtain $B$. The remaining coordinates give the three parameters and their linear form. The first coordinate is not $F$-linear in the parameters, so $\rho(B)=4$. Put $f(b)=b_1^3$. The seed is additive, but this function is not additive since it detects a nonzero first symbol. The output has rank $15+4+1=20$. Square the three free coordinates at position one and the corresponding $y_1$. Squaring is additive and involutive on this field, so subtracting the new free sums recovers a seed in $H$. The new rank is at most $15+3+1=19$. Thus even an intermediate relabeling of a linear seed can change the conclusion.

## 2. A sharp overlap criterion

Suppose $q>2$ and $H\le F^J$ is linear of covering radius at most one. Every word then agrees with some $h\in H$ outside at most one position. Let $C$ be any set satisfying

$$
q|C\cap H|>(q-2)|H|. \tag{2}
$$

**Theorem.** The set $C$ is rank-minimal. There is no size or distance assumption on $C$ beyond (2).

**Proof.** Fix a relabeling $g$. An affine equation holding throughout $gC$ pulls back to an equation

$$
\sum_{j\in S} f_j(x_j)=c, \tag{3}
$$

where each $f_j$ is a permutation of $F$. Indeed the nonzero coefficients can be absorbed in the permutations and the indices reordered.

Every permutation $f$ of $F$ has a polynomial representative of degree at most $q-2$. In the interpolation formula

$$
f(t)=\sum_{u\in F}f(u)\bigl(1-(t-u)^{q-1}\bigr)
$$

the coefficient of $t^{q-1}$ vanishes since $\sum f(u)=\sum u=0$. For the last equality multiply the sum by a field element outside $\{0,1\}$. Parametrize $H$ by a linear isomorphism from $F^d$. The left side of (3) minus $c$ is represented there by a polynomial of total degree at most $q-2$. By the Schwartz–Zippel bound, a nonzero polynomial of this degree vanishes on at most a fraction $(q-2)/q$ of the space. For $d=0$ the polynomial is constant and the conclusion is immediate. By (2) the equation therefore holds on all of $H$.

The full solution set of (3) is now precisely

$$
\{x\in F^J:x|_S\in\operatorname{pr}_S H\}.
$$

One inclusion follows because the equation only uses $S$. For the other take a solution $x$ and an $h\in H$ within distance one. If they differed at a position of $S$, a single summand would change by a nonzero amount, contradicting (3). This proves the equality. In particular the solution set is a linear subspace containing $C$, hence contains its affine span.

This argument works for every affine equation on $gC$. The intersection of their solution sets in the image is the affine span of $gC$. Thus $g(\operatorname{aff} C)\subseteq\operatorname{aff}(gC)$. Counting points gives $q^{\rho(C)}\le q^{\rho(gC)}$. $\square$

**Equality and prior work.** [Avgustinovich and Gorkunov (2019)](https://doi.org/10.1134/S1990478919040021) proved the intersection bound for distinct equal-size codes equivalent to linear codes and gave the transposition construction. Here the inverse image of the new affine span need not have the size of $H$. The radius argument allows arbitrary $C$. For permutation polynomials see also [Konyagin and Pappalardi](https://arxiv.org/abs/math/0106232).

For $q>3$ consider a linear perfect Hamming code $H$ of redundancy $m\ge 2$. Its parity-check columns represent all projective points of $F^m$. Each coordinate maps $H$ onto $F$ because the other columns span $F^m$. Indeed a removed vector is a difference of two vectors on other projective points. Transpose two nonzero letters at that coordinate to form $C$. Exactly $(q-2)|H|/q$ words stay in $H$, since a moved word is distance one from its original. Puncturing the chosen coordinate is injective on $H$, and $C$ is a graph over the resulting linear space. The graph function is a surjective linear coordinate form followed by that transposition. It is nonaffine, as is seen by restricting to a linear section of the form. An affine permutation fixing at least two distinct letters is the identity. Thus $\rho(C)=\rho(H)+1$ by the graph argument in §1. The inverse transposition lowers rank at equality in (2). Both codes are perfect.

**The radius restriction.** Take $q\ge4$ and $H=\{(a,a,b,b):a,b\in F\}$, of covering radius two. Replace the constant words zero and one by $(1,0,1,0)$ and $(1-v,0,v,0)$ with $v\notin\{0,1\}$ and $2v\ne1$. Such a choice excludes at most three letters. The $q^2-2$ retained words span $H$ affinely and satisfy (2). The map $x\mapsto(x_1-x_2,x_3-x_4)$ has kernel $H$ and sends the insertions to independent vectors. Thus the new code has rank four. Swapping zero with one in each of the last two coordinates preserves $H$ and takes the new code into the hyperplane $x_1-x_2+x_3-x_4=0$, lowering rank.

## 3. The all-rank construction of Phelps and Villanueva

Let $q\ge3$, $m\ge4$, $n=N_m=1+\cdots+q^{m-1}$. The Hamming code $H$ is the kernel of the matrix with one column per projective point of $F^m$. Its size is $q^{n-m}$ and each nonzero syndrome specifies a unique single error. Let $T_i$ be generated by weight-three words in $H$ using position $i$. [Phelps and Villanueva, Propositions 3.1, 4.1 and Theorem 4.2](https://doi.org/10.1023/A:1016510804974) translate $s\le m$ disjoint cosets $x_i+T_i$ within the construction by $\delta_i e_i$, $\delta_i\ne0$, giving $C$.

Each triple through $i$ lies on a line through its column. The $q+1$ columns of any such line have rank two, so the subcode supported there has dimension $q-1$. The lines partition the other positions into sets of size $q$. Hence

$$
\dim T_i\le(q-1)(n-1)/q=q^{m-1}-1=:D.
$$

Now $n-m-D=N_{m-1}-m+1\ge m$, since $N_{m-1}\ge1+3(m-2)\ge2m-1$. Also $m<q^{m-1}$ by induction from $m=4$. Thus

$$
q|H\setminus C|\le qm q^D<q^{D+m}\le |H|.
$$

This implies (2) and proves rank minimality. Only retention outside the given union was required.

The retained words affinely span $H$, since a proper affine subspace has size at most $|H|/q$. The switched cosets contribute exactly the space generated by the selected axes modulo $H$. Thus the initial rank is $n-m+s$ for $s$ linearly independent selected parity-check columns.

For one switch the distance from $b+\delta_i e_i$ to any unchanged word is at least three. Otherwise its difference from $b$ would show that the unchanged word belongs to the same coset, by a weight-three word through $i$. Internal distances are unchanged. Counting then shows that the balls of the replacement exactly fill the vacated region. These regions are disjoint, so simultaneous switches preserve perfectness.

For completeness, disjoint cosets can be chosen successively. Project the syndrome space onto the quotient by the span of columns $i,j$ for two distinct selected positions. In that quotient choose a representative for each projective point. Discard coordinates whose columns project to zero. Multiply each remaining coordinate by the scalar expressing its projected column in terms of its representative and sum within each projective class. The new syndrome is the projection of the old one. This maps $H$ onto the Hamming code of redundancy $m-2$. Indeed, lift the chosen representatives by a linear section and write each lift as a multiple of an original column. Placing the corresponding multiples of the desired entries at those positions lifts every zero-syndrome word into $H$.

Each generating triple through $i$ or $j$ maps to a word of weight at most two in the smaller code, hence to zero. Thus $T_i+T_j$ has codimension at least $N_{m-2}-(m-2)\ge m-2$ in $H$. Each earlier $x_j$ forbids precisely the coset $x_j+T_j+T_i$ for $x_i$. Their union occupies at most a fraction $(m-1)/q^{m-2}<1$ of $H$.

## 4. Formal coverage

* [SchonRank.lean](../../lean/SchonRank.lean) proves `RankKernel.Schon.preserves` under the stated hypotheses. Extend $f$ arbitrarily off $B$. Only its restriction matters. The linear perfect case for $q>2$ is `linear_base`.
* [SwitchStable.lean](../../lean/SwitchStable.lean) proves `RankKernel.small_switch_cover` using the [interpolation](../../lean/SwitchSZ.lean) and [covering](../../lean/SwitchClosed.lean) arguments. [SwitchSharpExistence.lean](../../lean/SwitchSharpExistence.lean) proves existence at equality with strict rank drop for every $q>3$ and redundancy at least two.
* [SwitchPhelps.lean](../../lean/SwitchPhelps.lean) proves `RankKernel.phelps_rank` from the length, perfectness and size of $H$, the exceptional-set size bounds and retention. The geometry connecting these assumptions to the paper, perfectness of the switched code, its starting rank, the seed counterexample and the radius-two example are written arguments.

We make no general assertion about the later [Phelps, Rifà and Villanueva construction](https://doi.org/10.1007/s10623-004-3989-x) or all switches in Remark 1. Searches through 12 December 2026 did not locate these rank-minimality results. Full text of that later paper and of [Gorkunov and Danilko on reconstruction](https://doi.org/10.1109/REDUNDANCY48165.2019.9003314) was unavailable for this comparison. Priority remains unconfirmed.
