# A counterexample to sharpness of the Freixas–Kurz Banzhaf–Shift construction

## Question and answer

Freixas and Kurz give a family of weighted games in [Lemma 10, p. 18](https://arxiv.org/pdf/1411.0944v1#page=18) and ask immediately after its proof [on p. 19](https://arxiv.org/pdf/1411.0944v1#page=19) whether the construction is tight in general. This is a question about **raw Banzhaf and raw Shift**, separate from their numbered Conjecture 1.

**The answer is no.** With 39 voters the following strong weighted games have the indicated exact costs. A bracketed exponent denotes a multiplicity.

| Game | Cost of the game |
|---|---|
| Lemma 10, $[650;326,325,27^{[12]},13^{[25]}]$ | $12\,619\,936\,875/12\,619\,936\,877$ |
| $[765;391,390,34^{[11]},15^{[26]}]$ | $12\,653\,826\,951/12\,653\,826\,953$ |

The second exceeds the first by $67\,780\,152/159\,690\,497\,399\,341\,245\,781$. Thus it also gives a strictly stronger lower bound on the cost over games with at most 39 voters, including when restricted to strong games. We do not claim that the second game is optimal or that 39 is the first possible counterexample.

A modification beats the Lemma 10 game for **every $n\ge168$**. The proof below combines an elementary estimate with a finite integer check. The 39-voter answer stands independently of that extension.

## Counting the scores

A player is critical in a winning coalition if removing that player loses. Raw Banzhaf $B$ counts coalitions where the player is critical. A minimal winner has every member critical. A minimal winner is shift-minimal if substituting any strictly less desirable outside voter for an inside voter loses. Raw Shift $S$ counts shift-minimal winners containing the player. Voter $i$ dominates $j$ if $T+j$ winning implies $T+i$ winning for every base $T$ containing neither voter. Dominance is strict if the converse fails. See [Freixas–Kurz, §§2 and 4](https://arxiv.org/pdf/1411.0944v1#page=4).

For $i$ dominating $j$ write $\mathcal D_{ij}=\{T:T+i\text{ wins},\ T+j\text{ loses}\}$ over sets excluding both. Then
$$
 B_i-B_j=2|\mathcal D_{ij}|.
$$
Indeed for each such $T$, player $i$ is critical in $T+i$ and in $T+i+j$, while $j$ gets no credit. If both replacements have the same outcome the two scores get equal contributions from this group. A strict pair with reversal $S_j-S_i>0$ therefore requires the Banzhaf share in $\alpha B+(1-\alpha)S$ to be at least
$$
 \frac{S_j-S_i}{S_j-S_i+B_i-B_j}.
$$
The cost of a game is the largest such threshold, or zero if none is required.

### A four-type family

Take integers $k\ge2,\ell\ge1$ and positive integers $x,y$ such that
$$
 x>2y,\qquad \gcd(x,y)=1,\qquad y>k,\qquad \ell y\ge kx+1.
$$
Set $L=\ell y$, and use the game
$$
 G(k,\ell,x,y)=[kx+L+1;\ L+1,L,x^{[k]},y^{[\ell]}].
$$
Call the first two players $i,j$ and the remaining types $X,Y$. The voters other than $i,j$ fall one unit short of the quota together. The pair $\{i,j\}$ wins. The sum of all weights is at least twice the quota, so every loser has a winning complement.

A set with $u$ voters of type $X$ and $v$ of type $Y$ belongs to $\mathcal D_{ij}$ precisely when $ux+vy=kx$. Coprimality forces $y\mid k-u$, hence $u=k,v=0$. Thus $B_i-B_j=2$. This also proves $i$ strictly dominates $j$. The pair $\{i,j\}$ loses on replacing $j$ by an $X$, so $j$ strictly dominates $X$. The exact-quota winner consisting of $i$ and all $X$ loses on replacing an $X$ by a $Y$. Thus all four types are strictly ordered as listed, a point necessary when using shift-minimality.

The pair $\{i,j\}$ is shift-minimal since even $\{i,X\}$ loses. Among winners containing $i$ but not $j$, a shift-minimal one must lose upon the substitution $i\to j$, so the unique possibility is $i$ with all $X$. This is indeed shift-minimal by exact weight. For a winner containing $j$ but not $i$, let $a$ count the **omitted** $X$ voters. It needs at least
$$
 b(a)=\left\lfloor ax/y\right\rfloor+1
$$
voters of type $Y$, and $1\le b(a)\le\ell$. Only equality can give minimality. At equality the surplus is below $y$, so every member is critical. Every possible downward shift decreases the weight by at least $y$, since $x-y>y$ and $L-x\ge(k-1)x+1>y$. Thus these, and only these, are the shift-minimal winners of this kind.

It follows that
$$
 H(k,\ell,x,y)=\sum_{a=0}^k\binom{k}{a}\binom{\ell}{\lfloor ax/y\rfloor+1},
 \qquad S_i=2,\quad S_j=1+H.
$$
Each $X$ voter belongs to at most $1+H$ shift-minimal winners and at least one, and each $Y$ voter belongs to at most $H$. Thus every reversal is at most $H-1$, including that between $X$ and $Y$. Each strictly ordered pair has Banzhaf gap at least two. The first pair attains both bounds and therefore
$$
 \boxed{c(G(k,\ell,x,y))=\frac{H-1}{H+1}}. \tag{1}
$$

### Comparison at 39 voters

In Lemma 10 the parameters are $k=12,m=0,t=325$. This gives $G(12,25,27,13)$, with $b(a)=2a+1$. The new game is $G(11,26,34,15)$. Both satisfy the displayed hypotheses. The new minimum counts $b(a)$ for $a=0,\ldots,11$ are
$$
 1,3,5,7,10,12,14,16,19,21,23,25.
$$
The two sums for $H$ are respectively $12\,619\,936\,876$ and $12\,653\,826\,952$. Formula (1) proves the result. In applying Lemma 10 one must count only the unique minimum number of light voters for each choice of the other type, as in the prose of its proof. Any larger count permits deletion and cannot qualify for the raw Shift score.

[verify_shift.py](verify_shift.py) independently enumerates all 1,352 and 1,296 coalition types, determines strict desirability by actual substitutions, and checks each present voter's criticality and all possible downward shifts. It counts labelled coalitions with binomial multiplicities. The per-voter scores in type order are

| Game | Raw Banzhaf | Raw Shift |
|---|---|---|
| Lemma 10 | $(137438953473,137438953471,25941331001,12788034871)$ | $(2,12619936877,6485332751,6394017436)$ |
| New | $(137438953473,137438953471,26677420453,12653826951)$ | $(2,12653826953,6326913477,6326913476)$ |

The comparison also beats the first-pair bounds of the earlier sizes in the Lemma 10 family. For $n=3h+3+m$, $m\in\{0,1,2\}$, its sum is
$$
 \sum_{a=0}^h\binom ha\binom{2h+1+m}{2a+1}.
$$
This sum increases when $m$ increases at fixed $h$. Passing from $m=2$ to the next $m=0$ preserves the upper parameter of the second binomial and increases $h$ by one. Every old term is at least preserved and there is a further positive term. The same counting for $h=1$ gives the first-pair reversal equal to the sum minus one, since any change in the status of $\{i,j\}$ cancels in the difference.

## Strict improvement for every $n\ge168$

Write $n=3k+6+m$ with $m\in\{0,1,2\}$, so $k\ge54$. Let
$$
 \ell=2k+4+m,\qquad
 p=\begin{cases}2&m=0,1,\\3&m=2,\end{cases}
 \quad d=2p-1,\quad y=dk+1,\quad x=2y+d^2.
$$
The new game is $G(k,\ell,x,y)$. Indeed $\gcd(y,d)=1$ and $kx=(2k+d)y-d$, with $2k+d<\ell$. The Lemma 10 game is $G(k+1,\ell-1,2k+5,k+2)$, for which $b(a)=2a+1$. Write $H_{\rm new},H_{\rm old}$ for the corresponding sums. We show $H_{\rm new}>H_{\rm old}$.

For $54\le k\le511$ this strict integer inequality is checked in [verify_range.py](verify_range.py) for each $m$. Its finite loop builds the rows by $\binom{s}{a+1}=\binom{s}{a}(s-a)/(a+1)$ and compares the two sums without any floating-point evaluation. The rest of the proof assumes $k\ge512$.

### Centering the sum

Replace $b(a)$ in the new sum temporarily by $2a+p$ and denote the resulting sum by $H_*$. Write
$$
 P(z)=(1+z^2)^k(1+z)^{\ell-1},\qquad P_j=[z^j]P(z).
$$
By expanding the factors and replacing $a$ by the complementary index in the first binomial,
$$
 H_*=[z^{2k+p}]\,(1+z)P(z),\qquad
 H_{\rm old}=[z^{2k+3}]\,(1+z^2)P(z).
$$
The difference is $P_{2k+2}-P_{2k+3}$ for $m=0,1$, and $P_{2k+2}-P_{2k+1}$ for $m=2$. In each case this subtracts a coefficient one step farther from the center from a central coefficient. Put $\delta=0$ for $m=1$ and $\delta=1/2$ otherwise. By integrating the monomials on the unit circle, taking real parts and using symmetry,
$$
 \frac{H_*-H_{\rm old}}{2^{k+\ell-1}}
 =\frac1\pi\int_0^\pi
 (\cos t)^k(\cos(t/2))^{\ell-1}
 \big(\cos(\delta t)-\cos((\delta+1)t)\big)\,dt.
$$
Here the product of cosine powers comes from factoring the central phase out of $P(e^{it})$. The last factor is either $2\sin^2(t/2)$ or $2\sin t\sin(t/2)$, nonnegative throughout. On $[0,1/\sqrt k]$ each cosine power is at least $1/2$ by $\cos u\ge1-u^2/2$, Bernoulli's inequality and $\ell-1\le2k+5$. The last factor is at least $2t^2/\pi^2$ there by $\sin u\ge2u/\pi$ on $[0,\pi/2]$. The integrand stays nonnegative through $\pi/2$. On the remaining half interval the second cosine power is at most $2^{-(\ell-1)/2}$ and the last factor is at most two. Hence
$$
 \frac{H_*-H_{\rm old}}{2^{k+\ell-1}}
 \ge\frac{1}{6\pi^3 k^{3/2}}-2^{-k}. \tag{2}
$$

### Bounding the cost of rounding

If $|a-k/2|\le k/11$, then $p-1\le d^2a/(dk+1)<p$. This follows by substituting $9k/22\le a\le13k/22$ for $d=3,5$. On this interval $b(a)=2a+p$. Outside it, $|2a+p-\ell/2|\ge2k/11-1/2\ge k/6$.

For independent fair binomials $A,B$ with $k,\ell$ trials, respectively, the lost terms in $H_*$ are bounded above by $2^{k+\ell}$ times the probability that $|A-k/2|>k/11$ and $|B-\ell/2|\ge k/6$. For a fair binomial $X$ with $s$ trials the elementary bound $\Pr(|X-s/2|\ge t)\le2e^{-2t^2/s}$ follows by applying Markov's inequality to $e^{u(X-s/2)}$, using $\cosh(u/2)^s\le e^{su^2/8}$ from the power series, setting $u=4t/s$ and using symmetry. Since $\ell\le21k/10$ we get
$$
 \frac{H_*-H_{\rm new}}{2^{k+\ell-1}}
 \le 8e^{-(2/121+5/189)k}\le8e^{-k/24}. \tag{3}
$$
Finally $2^{-k}+8e^{-k/24}\le9e^{-k/24}<1/(384k^{3/2})$ for $k\ge512$. For the last inequality, $k^{3/2}e^{-k/24}$ decreases beyond 36 and at 512 it suffices that $(5/2)^{21}>9\cdot384\cdot512\cdot23$. Combining (2) and (3) with $\pi<4$ gives strict improvement.

This proves failure of the proposed sharpness for all these sizes. It leaves open the optimal raw Banzhaf–Shift cost in general.
