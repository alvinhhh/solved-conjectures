# The Bernoulli clock

[Catalogue](../../README.md) · [Proof](PROOF.md) · [Positivity proof](POSITIVITY.md) · [Greatest multiplier](../../lean/ClockGreatest.lean) · [Density weights](../../lean/ClockMaximum.lean)

**✅ Fully Lean verified · Unrefereed**

[El Maazouz and Pitman, p. 8, Question 3.8 and Conjectures 3.6–3.7](https://arxiv.org/pdf/2210.02027v2#page=8) concern the factorially normalized Bernoulli polynomials $b_n=B_n/n!$. The [journal article](https://doi.org/10.1017/S0963548323000421) appeared in 2024. We use the authors' January 2024 revision.

## Greatest multiplier at degree $n$

**Question 3.8 is the result counted here.** The statements about Conjectures 3.6 and 3.7 are companions. The exact multiplier and every index attaining it are proved in Lean for every positive degree. The asymptotic expansions are separate written results.

The largest $c_n$ for which $1-c_nb_n$ has nonnegative Bernstein coefficients at degree $n$ is

$$
 c_n=\frac{n!}{\sum_{j=0}^{k}\binom kjB_{n-j}(0)}.
$$

Here $k$ is any index from the following table, indexed from zero. It lists **all** indices at which a coefficient becomes zero at the threshold.

| Degree | Indices |
|---|---|
| $1$ | $1$ |
| $2$ | $0,2$ |
| $4t$, $t\ge1$ | $2t$ |
| $4t+1$, $t\ge1$ | $3t$ |
| $4t+2$, $t\ge1$ | $0,1,4t+1,4t+2$ |
| $4t+3$, $t\ge0$ | $t+1$ |

The first multipliers are $2,12,36,180,1800,30240$. To locate the sign change near a quarter of the row, the [proof](PROOF.md) pairs Bernstein coefficients in two ways. A binomial average determines the sign on one side. Concavity of the prefix sums gives the other sign. The proof also gives a two-term asymptotic for $c_n$.

## Two related conjectures

For Conjecture 3.6 the maximum absolute error tends to zero. More precisely it is $\Theta(1/n)$, ruling out the geometric rate suggested after the question. Comparing samples with and without replacement gives the first signed correction uniformly across the grid.

For Conjecture 3.7 the [ordinary Bernstein coefficients](POSITIVITY.md) of $1-2^nb_n$ lie in the sharp interval $[2/3,5/3]$ for $n\ge2$. The paper uses density weights, so divide these coefficients by $n+1$. At $n=1$ the only weights are $(1,0)$. Nonnegativity therefore holds for all positive degrees and strict positivity begins at degree two.

## Prior work

The coefficient formula appears in the original paper, equation (3.8). [Kellner, equations (1.1)–(1.5)](https://arxiv.org/pdf/2105.15049#page=1) gives the same shifted Bernoulli sums and their recurrence and reciprocity. In that notation the entry at $i$ is $B_{i,n-i}$. Nonvanishing alone does not locate the sign change.

The alternating middle sign already follows from [K.-W. Chen, equations (10) and (27)](https://www.mdpi.com/2227-7390/10/12/2033), citing his 2005 Theorem 5.5. In Chen's notation $2c_h=T_{2h,h}$. The continued fraction for $-m(-x)/(c_0x)$ has successive tails $(1-a_i x-b_{i+1}x^2 F_{i+1})^{-1}$ with positive parameters. Finite truncations ending in $1$ have nonnegative coefficients, and at the top the coefficient of $x^h$ is at least $a_0^h$. Each additional level affects only terms two degrees further out, so the coefficients stabilize. This gives $(-1)^h T_{2h,h}>0$. The two adjacent quarter signs in [§6](PROOF.md#6-the-two-signs-by-reflection) locate the maximizer in the next odd row.

Both basic conjecture conclusions also follow from classical bounds.

- [Rivlin, Theorem 4, p. 51](https://nvlpubs.nist.gov/nistpubs/jres/74B/jresv74Bn1p47_A1b.pdf#page=5) bounds the error between a degree-$m$ Bernstein coefficient and the corresponding grid value of $\sum_s d_s x^s$ by $\sum_{s\ge2}(s-1)^2|d_s|/m$. For $(2\pi)^n b_n$ one has $|d_s|\le4(2\pi)^s/s!$ by the Bernoulli Fourier formula. At $m=2n-1$ this gives the conjectured convergence.
- [Lubinsky and Ziegler, Theorem 1.3](https://doi.org/10.4153/CMB-1990-033-1) bounds the ordinary Bernstein coefficient of $b_n$ at $k$ by its uniform norm times $\binom{2n}{2k}/\binom nk$.

The ratio $R_{n,k}=\binom{2n}{2k}/\binom nk$ satisfies $R_{n,k+1}/R_{n,k}=(2n-2k-1)/(2k+1)$, so a central index gives its maximum. There $\binom n k$ is maximal too, hence Vandermonde gives $\binom{2n}{2k}\le2^n\binom nk$. For $n\ge3$, [the Fourier formula](https://dlmf.nist.gov/24.8.i) bounds the absolute coefficient of $2^n b_n$ by $2\zeta(n)(2/\pi)^n<2/3$, using $\zeta(3)<5/4$ and $\pi>25/8$. The first two rows can be evaluated directly.

A targeted search through 12 December 2026 did not locate the complete index table or the signed correction for the clock. Coverage is limited, particularly for citations and restricted journal texts. No priority claim is made.

## Verification

[`question_3_8`](../../lean/ClockGreatest.lean) proves a greatest element among all real multipliers with some nonnegative coefficient vector. It works on any domain containing $(0,1)$, including $[0,1)$ and the whole real line. [`clock_maximum`](../../lean/ClockMaximum.lean) gives the same result for the density basis $f_{k+1:n+1}=(n+1)P_{n,k}$. Its weights sum to one. They are the ordinary coefficients divided by $n+1$, so their signs and zeros agree.

[`threshold_formula`](../../lean/ClockFormula.lean) identifies the displayed binomial formula for any maximizing index. [`raw_table` and `PeakAt`](../../lean/ClockWinners.lean) cover the full table, including the exceptional first two rows. The [positive](../../lean/ClockQuarter.lean) and [negative](../../lean/ClockNegative.lean) quarter signs are proved for all even rows by finite sums. Neither relies on an external computation.

Follow the [pinned Lean setup](../../lean/README.md). Run both roots from the repository root to check all 26 modules and 102 named declarations.

```sh
(cd lean && lake env python3 -B check.py ClockMaximum ClockLimit)
```

The [Lean proof of convergence](../../lean/ClockLimit.lean) applies to every real coefficient array satisfying the paper's proved density identity (3.2). [Existence and uniqueness of the relevant coefficients](../../lean/ClockIdentity.lean) are proved. The derivation of (3.2) from the random permutation model is given in prose. The formal bound is $4e^{8\pi}/n$. [The degree-preserving proof](../../lean/ClockAnswer.lean) includes the sharp uniform bounds, and [the real identity](../../lean/ClockDensity.lean) includes the forced first-row zero on the half-open interval.

The matching lower bound on the convergence error, its signed correction and the two-term asymptotic for the multiplier have written proofs.

Run the three Python 3.10+ checks from this directory. They use only the standard library.

```sh
python3 -IB verify.py
python3 -IB crossings.py
python3 -IB positive.py
```

[The first check](verify.py) tests the signs in the first 1,023 even rows by integer prefix sums. It also checks the clock insertion rule, collision estimates and numerical bounds. [The second check](crossings.py) recomputes those signs from tangent numbers. [The degree-preserving check](positive.py) compares exact coefficient formulas through degree 128 and reconstructs the polynomial through degree 24.

### Independent sign calculation

Let $D=(1+t^2)d/dt$. In row $s$ and column $j\ge s$, [the second checker](crossings.py) stores the coefficient of $t^{j-s+1}$ in $D^{j+s-2}t$. Row one contains the leading coefficients $(j-1)!$. Applying $D$ gives the update from column $j-1$ in the current row and column $j$ in the preceding row with multipliers $j-s$ and $j-s+2$, respectively. The diagonal is the coefficient of $t$ in $D^{2j-2}t$, hence the derivative $\tan^{(2j-1)}(0)$. The [tangent series](https://dlmf.nist.gov/4.19.E3) recovers $B_{2j}(0)$ exactly. The checker uses these values in the binomial formula above with a positive common denominator. This avoids the centered-prefix recurrence used in the first check.
