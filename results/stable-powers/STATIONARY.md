# Counting stationary points, including contact at the threshold

In fact every turn counted in the [main proof](PROOF.md) is simple, and there are no other stationary points except one double stationary point when $c=R(a,b)>a$. Here multiplicity refers to the zero of the density's first derivative. We give the additional argument since a bound on turns alone would not exclude horizontal shoulders.

Write $S=-f'/f$. For every $v>0$ both $\{S>v\}$ and $\{S\ge v\}$ are intervals, possibly empty or unbounded. Indeed if two endpoint values strictly exceed $v$ and a middle value does not, choose $c$ strictly between $v$ and the lesser endpoint value. This gives the forbidden three signs for $g_c'$. Intersecting the strict superlevel sets for $0<c<v$ gives the weak superlevel result. The analytic function $S$ has no constant interval since a single exponential cannot be a probability density on the whole line. Consequently every positive level is taken at most twice. If it were taken three times, $S$ would be at least that level between the outer points and strictly above it somewhere on either side of the middle point, contradicting the strict superlevel property.

In particular, for $h=g_c'=e^{cx}f(c-S)$ with $c>0$, a zero between two neighboring negative signs is impossible. At a zero between two neighboring positive signs, $h$ is nonnegative everywhere. Indeed, an additional negative value would force the weak superlevel set $\{S\ge c\}$ to cross one of the positive neighborhoods.

We can remove any two fixed unselected exponential factors on one nontrivial side. For clarity, choose indices omitted by every $\lfloor j/a\rfloor$ when $a<1$ and use the reflected side otherwise. For large $N$ neither index is the extra final pole. Remove one factor and then two. At each stage the resulting transforms converge to the original transform multiplied by the corresponding linear factors. The limit is a characteristic function by the continuity theorem, and the same proof with two further unselected indices gives uniform convergence of the densities. Polynomial factors preserve the exponential Fourier decay. Thus these two new densities are positive analytic and have the sign and level properties just proved. The original density is recovered by convolution, one exponential at a time.

In a single such step let $u$ be the input density and $f$ the output, with signed rate $p\ne0$ (negative for reflection). Differentiating the one-sided integral gives $f'+pf=pu$. Therefore

$$
 h'+(p-c)h=p(e^{cx}u)'.
$$

At an odd zero of $h$ of multiplicity at least three, $(e^{cx}u)'$ would have an even zero, hence would be nonnegative everywhere by the preceding argument for $u$. But a nondecreasing $e^{cx}u$ gives a nondecreasing $e^{cx}f$, by integrating its translates with positive weights, which rules out that odd zero. Thus every odd zero is simple. Applying this conclusion also to the once-peeled density rules out any even zero of $h$ of multiplicity at least four.

In the rising and falling cases a negative derivative occurs, so all zeros are simple. In the monotone case a zero requires $S=c=R(a,b)$. If $R(a,b)>a$, this maximum is attained because the right limit is $a$ and $S$ is nonpositive far to the left. The maximum is unique, and the derivative has a double zero there by the preceding argument. When $R(a,b)=a$ no finite point attains it. Otherwise the interval property and the limit $S(+\infty)=a$ would force $S=a$ on a whole right half-line. Passing from $x$ to $e^{-cx}$ preserves multiplicities because it is an analytic diffeomorphism with nonzero derivative. This proves the asserted stationary-point counts.
