# How far can the real-load formula be used?

Jonathan Burns's [classic filter](https://arxiv.org/pdf/1908.04810v1#page=27) inserts one uniform $k$-subset of $m$ boxes per item. A positive integer number of insertions gives the probability that the occupied boxes cover a fresh independent query. [Corollary 27](https://arxiv.org/pdf/1908.04810v1#page=36) also considers a real optimum for the one-point curve. Here we examine the real continuation of equation (60) itself, in connection with [Conjecture 28](https://arxiv.org/pdf/1908.04810v1#page=37). We make no assumption about a physical interpretation of fractional insertions.

For $r\ge1$, put
$$
 p_{m,k}(r)=\sum_{i=0}^k(-1)^i\binom ki
 \left(\frac{\binom{m-i}k}{\binom mk}\right)^r,
 \qquad F_{m,k}(r)=-\frac rm\log p_{m,k}(r)
$$
where the latter expression requires $p_{m,k}(r)>0$. Divide $F$ by $\log2$ to get bits.

| Committee range | Result for real loads |
|---|---|
| $1\le k\le m$ | Already at $m=64,k=62$ the continuation changes sign, and $F$ is unbounded above on the part where $0<p<1$. |
| $1\le k\le m/2$ | $p$ is strictly increasing from $1/\binom mk$ to $1$, and $F$ has a finite maximum. |
| $1\le k\le m/2$, even $m$ | The global maximum is $m^{-1}\log\binom m{m/2}$, attained only at $r=1$, $k=m/2$. |

Within the lower half, the real peak for size two strictly exceeds that for size one for every $m\ge4$. For each fixed $k$ the real peak for $k+1$ exceeds that for $k$ for all sufficiently large $m$. The uniform comparison for every adjacent pair and every admissible size is left open. Rounding the load to an integer can reverse the order.

## Proofs

* [Sign change and unboundedness](FAILURE.md) gives a rational certificate and an infinite family.
* [Positive interpolation and peak comparisons](POSITIVE.md) uses shifted Jacobi polynomials. The [inversion estimate](PAIRING.md) controls all off-diagonal signs of the generator.
* [The global optimum on the lower half](ALL.md) uses a [Gaussian moment lower bound](DEATH.md), an [integer interval calculation for the small even sizes](FINITE.md), and three sufficient inequalities on a two-dimensional rectangle for every larger even size.

## Reproduction and formal scope

Run the two standard-library programs from this directory with Python 3.10 or newer.

```sh
python3 -IB finite.py
python3 -IB rectangles.py
```

The first checks 78,053 intervals across 3,081 pairs. The second checks 4,984 rectangles. Either exits with an exception on an unresolved region. The [finite proof](FINITE.md) and [large-size reduction](ALL.md) describe the enclosures and coverage.

The Lean 4.35.0 proof covers the unrestricted real-load obstruction. Compile [CommitteeReal](../../../lean/CommitteeReal.lean) and then [CommitteeInterpolation](../../../lean/CommitteeInterpolation.lean) with matching mathlib. The theorem `CommitteeReal.unrestricted_failure` uses the full sum and gives, for every real threshold, a load in $[1,65/64]$ with $0<p<1$ and efficiency above that threshold in natural units. The lower-half results and the asymptotic family are written proofs. The global lower-half argument includes the two exact computations above.
