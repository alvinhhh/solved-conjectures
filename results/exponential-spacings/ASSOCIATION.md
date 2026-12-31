# Association of all exponential spacings

Let the independent lifetimes $X_a$ have exponential rates $r_a>0$, for $a$ in a finite set $S$. Put $X_{(0)}=0$ and write the spacings in order of occurrence,
$$
 D(S)=(X_{(1)},X_{(2)}-X_{(1)},\ldots,X_{(n)}-X_{(n-1)}).
$$

**Theorem.** The entire vector is associated. For any bounded coordinatewise nondecreasing Borel functions $f,g$,
$$
 \operatorname{Cov}(f(D(S)),g(D(S)))\ge0.
 \tag{1}
$$
The same holds for square-integrable tests. If the rates are not all equal, the inequality is strict whenever neither test is almost surely a function of the first spacing alone.

In particular, the covariance of any two distinct spacings is nonnegative, as [Khaledi and Kochar conjectured on p. 466](https://web.pdx.edu/~kochar/Papers/d_papers/PEIS2000.pdf#page=6). Both this covariance and the covariance of the two indicators of exceeding given positive thresholds vanish exactly when the rates are all equal or the pair includes the first spacing.

## The race and its weighted prefixes

Sort the labels in order $r_1\le\cdots\le r_n$, breaking ties arbitrarily. Write $L=\sum r_a$ and $S-a=S\setminus\{a\}$. The first spacing has rate $L$ and is independent of the first label $I$, which has probabilities $r_a/L$. Given $I=a$, the remaining spacings have the law of $D(S-a)$ independently of the first spacing. Indeed the density at $t$ of first failure at $a$ with all other clocks surviving to times $t+u_b$ is
$$
 r_a e^{-Lt}\prod_{b\ne a}e^{-r_b u_b}\qquad(t,u_b\ge0).
$$
This also proves that the first spacing is independent of the whole later vector. We take $D(\varnothing)$ to be the empty vector.

The point is to compare one deletion with a **mixture** of earlier deletions. For a bounded increasing Borel test $\phi$ on $n-1$ coordinates put
$$
 h_i=\mathbb E\phi(D(S-i)),\qquad R_i=r_1+\cdots+r_i.
$$

**Deletion lemma.** For $i\ge2$,
$$
 h_i\ge\frac1{R_{i-1}}\sum_{j<i} r_j h_j. \tag{2}
$$
The inequality is strict if some $r_j<r_i$ for $j<i$ and $\phi$ is not almost everywhere constant on the positive orthant.

We prove the lemma by induction on $n$. A singleton has no comparison. In a smaller population, (2) implies that the rate-weighted running means are nondecreasing. In particular a nonempty suffix has mean at least that of its complementary nonempty prefix.

Fix $i$ and put $P=\{j:j<i\}$, $F=\{k:k>i\}$, $A=R_{i-1}$, $B=\sum_{k\in F}r_k$, $C=A+B=L-r_i$. Integrate out a common first gap, using a unit exponential $E$ independent of the residual race, and put
$$
 \psi(d)=\mathbb E_E\phi(E/C,d),\qquad
 u_{ab}=\mathbb E\psi(D(S\setminus\{a,b\}))\quad(a\ne b).
$$
This array is symmetric. The race formula gives
$$
 C h_i=\sum_{j\in P}r_j u_{ij}+\sum_{k\in F}r_k u_{ik},
 \qquad
 h_j\le\frac{\sum_{b\ne j}r_bu_{jb}}{L-r_j}\quad(j\in P). \tag{3}
$$
The inequality uses $E/(L-r_j)\le E/C$.

In the smaller population $S-j$ let $M_j$ be the rate-weighted mean of the entries $u_{jb}$ for $b$ in the prefix $(P\setminus\{j\})\cup\{i\}$. If $B>0$, let $N_j$ be the corresponding mean over $F$. The induction hypothesis applied to $\psi$ gives $M_j\le u_{ji}$ since $i$ ends the prefix, and $M_j\le N_j$ by the running-mean observation. Therefore
$$
 \begin{aligned}
 h_j&\le M_j+\frac{B}{L-r_j}(N_j-M_j)\\
    &\le M_j+\frac{B}{C}(N_j-M_j)\\
    &\le \frac{A}{C}u_{ji}+\frac1C\sum_{k\in F}r_k u_{jk}.
 \end{aligned} \tag{4}
$$
We increase the weight of the suffix before replacing $M_j$ by the last entry of the prefix. This order avoids any need to compare $N_j$ directly to $u_{ji}$. When $B=0$, the last bound follows from $h_j\le M_j\le u_{ji}$.

Average (4) over $j\in P$ with weights $r_j/A$. For each $k\in F$ apply (2) on $S-k$ at $i$ to get $\sum_{j\in P}r_j u_{jk}/A\le u_{ik}$. Now
$$
 \frac1A\sum_{j<i}r_jh_j
 \le \frac1C\sum_{j<i}r_j u_{ji}
       +\frac1C\sum_{k\in F}r_k\frac{\sum_{j<i}r_j u_{jk}}A
 \le h_i
$$
by symmetry and (3).

For strictness, all nonempty spacing vectors have strictly positive densities on their positive orthants, by the race formula. Suppose the first-coordinate section $t\mapsto\phi(t,d)$ is not almost everywhere constant for a positive-measure set of $d$. For a slower $j$ the inequality in (3) is then strict. Indeed a nonconstant bounded increasing function has strictly larger mean for the slower exponential clock, by integrating its nontrivial upper levels. This covers $n=2$ as well.

Otherwise $\phi$ agrees almost everywhere with a function of $d$ alone, so $\psi$ is not almost everywhere constant. If $F$ is nonempty, the induction comparison on $S-k$ is strict for every $k\in F$. If $F$ is empty, $n\ge3$ and we can choose $j\in P$ leaving at least one slower label in $P\setminus\{j\}$. Then $M_j<u_{ji}$ by induction. In either case the averaged comparison is strict. This proves the lemma.

## From deletion to association

Induct on $n$ starting with the constant empty vector. In one dimension nonnegative covariance of increasing functions follows by taking half the mean of the product of their increments between two independent copies. Given $I=a$, first condition on the initial spacing. The induction hypothesis gives nonnegative conditional covariance in the remaining coordinates. The two conditional means increase with the initial spacing, so their covariance is nonnegative too.

It remains to check the covariance of
$$
 v_a=\mathbb E[f(D(S))\mid I=a],\qquad
 w_a=\mathbb E[g(D(S))\mid I=a]
$$
as functions of $I$. These are deletion means for the two tests with an independent rate-$L$ initial gap integrated out. Denote their rate-weighted means through index $i$ by $\bar v_i,\bar w_i$. Subtract consecutive values of
$\sum_{a\le i}r_av_aw_a-R_i\bar v_i\bar w_i$ to get
$$
 \operatorname{Cov}(v_I,w_I)
 =\frac1L\sum_{i=2}^n\frac{r_i R_{i-1}}{R_i}
 (v_i-\bar v_{i-1})(w_i-\bar w_{i-1}). \tag{5}
$$
Every factor in parentheses is nonnegative by (2). Total covariance proves (1).

If a test is not almost surely a function of the first gap, integrating out that gap leaves a nonconstant test up to null sets. Indeed if its mean is constant almost everywhere in the remaining coordinates, then for any two points of this full-measure set a third point in the set dominates both. Monotonicity and equal means imply equality of their first-gap sections almost everywhere. Fixing one point and using Fubini proves the assertion. Hence if both tests meet the strictness condition and the rates differ, the $i=n$ term of (5) is strictly positive.

For square-integrable tests, clip both to $[-b,b]$ and pass to the limit in $L^2$. For strictness choose a finite $b$ making both clipped tests depend on more than the first gap, which exists by convergence and closure of the first-gap subspace. The original tests minus their clippings are also increasing, so each of the other three covariance terms in the expansion is nonnegative. This proves the full statement. Individual spacings are square-integrable since they are bounded by the sum of the lifetimes. If all rates agree, every successive total rate is deterministic and the gaps are independent. This completes the equality cases for two distinct spacings.

## A discrete consequence

The argument also applies to the successive remaining total rates themselves. Sample without replacement, each time with probabilities proportional to the remaining rates. Record the reciprocal total just before each draw. This vector is associated. In (3) replace the first gap by the deterministic reciprocal total. The weak deletion induction is unchanged, and in the association induction the first coordinate is constant. Taking the negatives of two decreasing tests also shows that the vector of remaining totals is associated.
