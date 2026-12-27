# Integer peaks in random committee coverage

**🟢 Partial Lean with computer-assisted proof · Unrefereed · 27 December 2026 UTC**

Take $n$ independent uniform $k$-subsets of $m$ points. Let $p$ be the probability that their union contains a new independent uniform $k$-subset. How does the best possible value of $-(n/m)\log_2 p$ depend on $k$ when $n$ ranges over positive integers?

[Burns’s Conjecture 28](https://arxiv.org/pdf/1908.04810v1#page=37) proposes strict increase up to the middle and a unique global optimizer for even $m$. The integer results separate these two assertions.

* **The first step can go down.** At $m=12$, the one-point peak at $n=8$ beats every two-point load. The two-point peak is at $n=4$. Both loads are unique.
* **The proposed global optimizer is correct.** For every even $m\ge2$ only $n=1$, $k=m/2$ attains $\log_2\binom m{m/2}/m$. For odd $m\ge5$, either middle layer at $n=1$ wins. For $m=3$ only $(n,k)=(2,1)$ wins.
* **Reversals recur.** Among even $m$, the first step goes down with limiting frequency $0.19471108698\ldots$. Each fixed adjacent pair exhibits both strict orders with positive frequency. The [general comparison](PAIRS.md) gives a criterion and a density formula for any two fixed committee sizes.

The [proof](PROOF.md) and [source discussion](REFERENCES.md) distinguish whole numbers of draws from the continuous interpolation used in part of the source. For real loads at $m=12$, the single value $n=7/2$ for two points beats the entire one-point curve.

The [real interpolation](real/README.md) has a unique global maximum for even $m$ on $1\le k\le m/2$, again at one draw and the middle layer. On the whole range of $k$ the formula can change sign. Already for $m=64$ and $k=62$, efficiency is unbounded where the interpolated value lies in $(0,1)$. The real comparison between every adjacent pair up to the middle remains open here.

## Verification

[BurnsAnswer.lean](../../lean/BurnsAnswer.lean) proves `CommitteePeak.integer_reversal` from explicit counts over finite sequences and independent queries. The [formal scope](FORMAL.md) lists the supporting modules. The proof of the global optimizer uses an integral bound and a short integer table. Its separately checked arithmetic and the first-pair density calculation can be reproduced with Python 3.10 or later.

```sh
set -e
for file in verify.py first_pair.py; do
    python3 -IB "$file"
    python3 -IBO "$file"
done
```

[CommitteeInterpolation.lean](../../lean/CommitteeInterpolation.lean) proves the real obstruction at $m=64$, $k=62$ directly from the sum in equation (60). The lower-half real maximum uses the written proof and two [exact enclosure checks](real/README.md#reproduction-and-formal-scope).

```sh
(cd real && python3 -IB finite.py && python3 -IB rectangles.py)
(cd real && python3 -IBO finite.py && python3 -IBO rectangles.py)
```
