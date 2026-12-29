# Source of the critical-point question

J. Borrego-Morell and H. Pijeira-Cabrera, [*Orthogonality with respect
to a Jacobi differential operator and applications*](https://www.sciencedirect.com/science/article/pii/S0022247X1300245X),
*Journal of Mathematical Analysis and Applications* **404** (2013),
491–500. [Preprint](https://arxiv.org/abs/1303.2479).

* [Journal p. 498](https://www.sciencedirect.com/science/article/pii/S0022247X1300245X/pdf#page=8)
  and [preprint p. 10](https://arxiv.org/pdf/1303.2479#page=10),
  between Theorem 5.1 and Lemma 5.2, give the question. The theorem
  establishes the $m=1$ case. The extension asks for simplicity,
  interval location and interlacing of the critical points for higher
  denominator degrees.
* [Section 6, preprint p. 13](https://arxiv.org/pdf/1303.2479#page=13)
  restates the extension to every $m$. The claim concerns individual
  degrees. The nearby assertion on accumulation points is separate.
* [Preprint pp. 1–2](https://arxiv.org/pdf/1303.2479#page=2) define
  the measure, differential operator and ordinary monic polynomial
  $L_n$. [Equations (2.6)–(2.8)](https://arxiv.org/pdf/1303.2479#page=4)
  give $Q_n=\widehat Q_n-\widehat Q_n(\zeta_n)$, so every choice
  of normalization point has the same derivative. The measure used
  in the [example](PROOF.md) has a strictly positive denominator on
  the entire line and a bounded reciprocal on the interval.
* Theorem 5.1 refers back to [Theorem 3.1, preprint p. 5](https://arxiv.org/pdf/1303.2479#page=5),
  whose recurrence uses $n>2m+1$. The example has $n=7,\ m=2$,
  within that range. The source's sign-change bound before Theorem 5.1
  leaves room for one nonreal pair. The example attains exactly that.

## Earlier results and the extent of the extension

The [transition proof](transition.md) treats symmetric Jacobi weights
and compares them to the Hermite case. The following sources distinguish
the ingredients from their application to the critical-point question.

* The two-term expansion and coefficient norm formula specialize
  [Borrego-Morell and Pijeira-Cabrera, (2.7)–(2.8), Lemma 3.2](https://arxiv.org/pdf/1303.2479#page=4).
  The sign-count argument and the weighted Rolle step occur in
  [the proof of Theorem 5.1](https://arxiv.org/pdf/1303.2479#page=10).
  [Theorem 4.1 and Corollary 4.3](https://arxiv.org/pdf/1303.2479#page=8)
  are asymptotic statements for a fixed modification.
* In the squared coordinate the change of measure is division by
  $s+t^2$, a Geronimus transformation without a mass. See
  [Branquinho, Huertas and Rafaeli, (8)–(11), Proposition 1](https://arxiv.org/pdf/1402.6256#page=5)
  for the consecutive-degree connection and ratio of Cauchy transforms.
  The exceptional-root test in the squared coordinate is classical
  quasi-orthogonality, as in [Szegő, Theorems 3.3.2 and 3.3.4](https://people.math.osu.edu/nevai.1/SZEGO/szego%3Dszego1975%3Dops%3DOCR.pdf#page=55).
  The proof here includes the sign argument to keep track of the change
  of multiplicity under squaring.
* [Groenevelt](https://doi.org/10.1006/jath.2001.3643), as summarized
  by [Gautschi, Example 6](https://www.cs.purdue.edu/homes/wxg/Madrid.pdf#page=46),
  gives a related limiting Sobolev result. It implies the small-$t$
  failure at odd $n$ when $a>0$ by the comparison below. In the
  ordinary part of that inner product the exponent is $a-1$, which
  excludes the degree-seven example's $a=0$.
* The Hermite statement being corrected appears in the [preprint,
  Proposition 4](https://arxiv.org/pdf/1504.03297#page=6) and
  [postprint, p. 8](https://e-archivo.uc3m.es/bitstreams/8c820f82-506d-4224-93b8-5d0b2e3f26ab/download#page=8).
  In (25) the neighboring Laguerre polynomials are evaluated at $x^2$.
  A negative zero in that variable gives nonreal zeros in $x$.
  The fixed-degree Hermite calculation is also recorded in the
  [companion note](../differential-zeros/centered.md).
* For the Hermite quantitative statements one can use
  [Segura, Theorem 1, Corollary 1 and (14)](https://arxiv.org/pdf/2010.11118#page=5).
  Set $j=n-1,\ \nu=j-1/2,\ x=\sqrt2\,t$.
  By the integral representation [DLMF 12.5.1](https://dlmf.nist.gov/12.5.E1),
  $\sqrt2\,r_j=jU(\nu+1,x)/U(\nu,x)=U(\nu-1,x)/U(\nu,x)-x$.
  Segura's bounds yield $j-1<2r_j(r_j+t)<j$.
  At $r_j=\delta_n/t_n$ these imply the Hermite bounds in the
  transition proof. The upper bound on $t_{n+2}^2$ is below the
  lower bound on $t_n^2$. For even $n$ this last comparison is
  $2(n+1)^2/((n+2)(n^2-2))<2(n-1)/(n(n-2))$, and for odd $n$
  it is $1/(2(n-1))<1/(2(n-2))$.
* For the Jacobi second-kind asymptotic compare
  [Szegő (4.61.1)](https://people.math.osu.edu/nevai.1/SZEGO/szego%3Dszego1975%3Dops%3DOCR.pdf#page=82)
  and [Nemes, Theorem 1.1, (1.11)](https://arxiv.org/pdf/2411.10942#page=4)
  with $2\xi=\operatorname{arsinh} t+i\pi/2$. The proof here uses its
  own estimates uniform as $t$ decreases to zero, and compares
  thresholds at every degree.

## Relation to the limiting Sobolev result

Use the notation of (1) and (3) in the [transition proof](transition.md)
and superscripts for the common Jacobi exponent. In the limit as the
derivative weight tends to infinity, the monic even Sobolev polynomial
of degree $n+1$, $n$ odd, has derivative $(n+1)P_n$ and zero
mean for exponent $a-1$. These equations follow by testing against
constants and dividing the other orthogonality equations by the derivative
weight. They form a nonsingular limiting system since they specify the
derivative and the constant. Thus that polynomial is
$$
    p_{n+1}^{(a-1)}+\frac{n+1}{n-1}c_n p_{n-1}^{(a-1)}.
$$
The exceptional-pair test gives
$c_n>(n-1)B_n^{(a-1)}/(n+1)$ for its nonreal pair. Equivalently,
$$
 y_n < \frac{n-1}{(n+1)(2n+2a-3)}
     < \frac{n+2a-1}{(n+2a+1)(2n+2a-3)}=\delta_n .
$$
The second inequality uses $a>0$. This proves the claimed implication
in that parameter range. The two thresholds differ.

## Scope of the source check

The title, identifiers, authors, citations and related Jacobi,
Sobolev and Geronimus results were screened through 29 December 2026.
The full publisher PDFs of some papers were unavailable. For the target
wording we used the preprint and indexed journal passages. For the
Sobolev limit we used Gautschi's account. These checks did not locate
an explicit earlier disproof of the Jacobi critical-point conjecture.
They do not establish priority. No independent novelty is attributed to
the classical transformations, the Hermite comparison or the limiting
Sobolev example.
