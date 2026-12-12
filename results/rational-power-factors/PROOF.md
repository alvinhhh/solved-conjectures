# Distinct rational powers in a finite word

[Statement and sources](README.md) · [Lower estimate](lower.md) · [Upper estimate](upper.md) · [Lean theorem](../../lean/WheelResult.lean)

Let $\gamma=(1+\sqrt5)/28$. For any word $w$, let $\mathrm{RP}(w)$ count distinct nonempty contiguous factors $v$ for which there exists an integer $p$ with $1\le p\le |v|/2$ and $v_i=v_{i+p}$ whenever both positions occur. This is the rational-power condition of [Li and Song, Sections 2–3](https://arxiv.org/pdf/2605.14955v1#page=3). Indeed the first $p$ letters generate $v$ by repetition with a possible final partial block. If the chosen block is itself a power, passing to its primitive root gives another admissible period. None of this changes the string being counted.

For $q\ge2$ let $\mathrm{RP}_q(n)$ be the maximum over length-$n$ words from a fixed $q$-letter alphabet. Let $\mathrm{RP}(n)$ allow arbitrary alphabets. The latter maximum exists because injectively relabelling the letters preserves the count, and at most $n$ letters occur. For $n=0$ the maximum is zero.

## The two estimates

1. [Binary construction and rounding](lower.md). For each $n$ a binary word has at least $\gamma n^2-n$ distinct rational-power factors. Periodic segments inside successive Fibonacci squares give disjoint contributions because their least periods are different. The last period is chosen close to the maximizer of a quadratic. The integer choices cost only a linear error. The count at every length is proved in [Lean](../../lean/PowerAnswer.lean).
2. [Uniform upper bound](upper.md). For every length-$n$ word $w$ with $a$ distinct letters,
   $$
   \mathrm{RP}(w)\le \gamma(n+1)^2+(n-a)/2.
   $$
   The proof first counts contributions from primitive periodic classes. Projection of cycles in the factor graphs restricts the available periods after two cycles appear together at an order with exactly one more edge than vertex. The rest of the proof sums the resulting bounds, including orders before the first such pair, gaps and the final incomplete interval. The [certificate construction](../../lean/WheelCertificate.lean) supplies all the hypotheses of the [upper estimate](BALANCE.md). The [recoding argument](../../lean/WheelAlphabet.lean) removes the order assumption on the alphabet.

These two arguments use the same period threshold, including equality at length $2p$. The lower proof may discard factors. The upper proof allows every class to contribute up to its own bound even when it fails to attain it.

## Conclusion

For each $n\ge1$,
$$
\gamma-\frac1n
\le\frac{\mathrm{RP}_2(n)}{n^2}
\le\frac{\mathrm{RP}_q(n)}{n^2}
\le\frac{\mathrm{RP}(n)}{n^2}
\le\gamma+\frac{2\gamma+1/2}{n}+\frac{\gamma}{n^2}.
$$
The middle comparisons hold by inclusion of the admissible alphabets. Both ends tend to $\gamma$, so both maxima have leading coefficient $\gamma$, with error $O(n)$ independent of $q$. The conclusion also holds if $q$ is allowed to vary with $n$ and is always at least two.

In fact $\gamma\le 1/7$ and $2n+1\le 3n$ for $n\ge1$, so $\gamma(2n+1)+n/2\le n$. Thus the normalized maximum lies within $1/n$ of $\gamma$. This gives an explicit uniform error bound and proves convergence for any sequence of alphabet sizes at least two. See `uniform_error` and `sharp_limit` in [WheelResult](../../lean/WheelResult.lean).

If a separate convention requires **every** letter of a fixed $q$-letter alphabet to occur, append a list of all $q$ letters to the binary construction of length $n-q$ for $n\ge q$. This preserves its distinct factors, so the lower bound is $\gamma(n-q)^2-(n-q)$ and the same limit follows for fixed $q$. On a one-letter alphabet the count is just $\max(0,n-1)$.
