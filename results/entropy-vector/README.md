# A probability vector majorizes its normalized entropy vector

[Catalogue](../../README.md) · [Proof](PROOF.md) · [Lean theorem](../../lean/EntropyAnswer.lean) · [Exact checks](verify.py)

**✅ Fully Lean verified · Unrefereed · 12 December 2026 UTC**

Let $p$ be a finite probability vector with $H(p)=-\sum_i p_i\log p_i>0$, using $0\log0=0$. For every continuous convex function $g$ on $[0,1]$,
$$
\sum_i g\left(\frac{-p_i\log p_i}{H(p)}\right)\le\sum_i g(p_i).
$$
This answers Amir's [Math Stack Exchange question 4954483](https://math.stackexchange.com/q/4954483) and [MathOverflow question 476966](https://mathoverflow.net/q/476966), both from August 2024. The displayed normalization is undefined at point masses, precisely the cases with $H(p)=0$.

## Key idea

The transform $-x\log x$ can reverse the order of the entries. For example, with $p=(4/5,1/10,1/10)$, the largest input gives the smallest output because $(5/4)^8<10$. The proof bypasses sorting by constructing a symmetric doubly stochastic matrix whose off-diagonal entries are proportional to the intercepts of secant lines. It works for **every concave function on $[0,1]$ with nonnegative endpoint values and positive normalizing sum**, including nonmonotone functions.

## Earlier work and scope

On Math Stack Exchange, [Amir proved the midpoint comparison](https://math.stackexchange.com/a/4955544) for the average of the original vector and its normalized entropy vector. [Terry Tao's accepted answer](https://mathoverflow.net/a/477014) reduces the question to an auxiliary two-variable inequality and explicitly leaves that estimate without a rigorous proof. [Amir's follow-up](https://mathoverflow.net/a/477110) pursues the estimate via Lambert $W$ and graphical evidence. The proof here establishes the requested majorization directly and makes no claim about the auxiliary estimate.

Classical results on ratios of sorted coordinates include [Marshall, Olkin and Proschan, Theorem 2.4, pp. 3–4](https://stacks.stanford.edu/file/druid:ym240mj9659/ym240mj9659_OLK-NSF-20.pdf#page=5). The order assumption matters here. Related Lorenz comparisons for increasing transformations with decreasing ratios are described in [Fellman (2016), Theorem 1](https://content.scirp.org/pdf/tel_2016060615565238.pdf). The simplex identity $\sum_{j\ne i}p_j=1-p_i$ is what allows our row bound even when the image changes order. A search through 12 December 2026 located no earlier complete argument for the stated arbitrary concave transformation. Priority remains open to further evidence.

## Verification

[EntropyMatrix.lean](../../lean/EntropyMatrix.lean) constructs the matrix. [EntropyAnswer.lean](../../lean/EntropyAnswer.lean) proves `EntropyVector.majorization` and `EntropyVector.normalized_entropy` for an arbitrary finite index type. The convex test function needs no additional continuity assumption in either formal statement. See the [reproduction instructions](../../lean/README.md) and [registry of nine declarations](../../lean/proofs.json).

From the Lean directory, run `lake env python3 -B check.py EntropyAnswer`. For a separate diagnostic check, run the following command in the result directory.

```sh
python3 -B verify.py
```

This checks 1,356 positive-sum rational cases against both sorted partial sums and matrix identities. The proof covers every dimension independently of these tests.

AI systems developed and formalized the proof and performed independent checks.
