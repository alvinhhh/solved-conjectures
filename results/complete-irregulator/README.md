# The minimum number of edge deletions for local irregularity

**✅ Fully Lean verified · Unrefereed · 24 December 2026 UTC**

[Ethan Z. Y. Luo, §9](https://arxiv.org/pdf/2612.33060v1#page=15) asks for a closed formula in the range left outside Theorem 6. Deleting as few edges as possible from $K_n$, we want the ends of every surviving edge to have distinct degrees.

Write $n=\binom h2+t$ with $1\le t\le h$, and put $D=h-t$. **For every $D>2t$, the answer is**

$$
I_e(K_n)=\binom h3+1+
\left\lceil\frac{(h-4)t}{2}+\sqrt{1+t(h+t-3)}\right\rceil.
$$

The [proof](PROOF.md) compresses the deficits in Luo's degree classes into two positions. Parity removes the rounding ambiguity. Only three classes need edges between them for the matching construction.

## Scope and prior work

[Bensmail et al.](https://arxiv.org/abs/2511.14514) gave the exact triangular case. [Luo](https://arxiv.org/abs/2612.33060) gives an exact algorithm for all orders, the degree-class cut used here and a closed formula for $D\le2t$. An [earlier manuscript dated 15 December 2026](https://github.com/xiao-qiu-qiu/local-irregular-extremal-lean/blob/6de6511a76e23136c6cd9873099a4fca28d1c9f3/paper/local_irregular_paper.tex) also handles part of the range here. Its offset is $d=D-2t+1$. In particular it covers $d=2$ for $t\ge2$ and fixed $d\ge2$ for $t\ge(d+5)^2$. The formula above covers the entire remaining range in Luo's question. The degree-balancing operation is related to [joint degree matrix realization](https://arxiv.org/abs/1302.3548).

Searches of preprints, references, public repositories and discussions through 24 December 2026 found no earlier closed formula for this entire range. Priority remains unconfirmed.

## Verification

[`Irr.complete_graph`](../../lean/IrrAnswer.lean) states the minimum over actual deletion graphs on any finite vertex type of the specified order. It uses the equivalent integer form of the formula in the proof. [IrrAccounting](../../lean/IrrAccounting.lean) identifies local irregularity of the complement and counts edges. [DeficitRoot](../../lean/DeficitRoot.lean) and [IrrThreshold](../../lean/IrrThreshold.lean) handle the square root and parity. [IrrPlace](../../lean/IrrPlace.lean) and [IrrBalance](../../lean/IrrBalance.lean) construct and equalize the required simple graph.

From the repository root, run

```sh
cd lean
lake exe cache get
lake env python3 -B check.py IrrAnswer
```

The supplemental [checker](verify.py) compares the formula to Luo's algorithm at all 7,957 eligible orders with $h\le220$. It builds actual graphs and exhaustively excludes smaller degree profiles for $h\le23$, and checks 32 boundary cases. Run `python3 -IB results/complete-irregulator/verify.py` from the repository root.
