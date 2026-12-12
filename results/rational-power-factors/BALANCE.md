# From periodic classes to the sharp upper bound

[Statement](README.md) · [Written proof](upper.md) · [Formal theorem](../../lean/PowerConclusion.lean) · [Finite examples](check_certificate.py)

Unrefereed. Lean 4.35.0 proves that the local data below suffice for the sharp estimate on **distinct contiguous factors**. [WheelCertificate](../../lean/WheelCertificate.lean) constructs these data for every word on an ordered alphabet. [WheelResult](../../lean/WheelResult.lean) gives the unconditional estimate on an arbitrary alphabet with decidable equality.

## The conditional theorem

Let $C(j)$ count distinct length-$j$ factors of the first $n$ letters of $w$. Set $N=n+1$, $b(j)=C(j+1)-C(j)$ and $\varphi=(1+\sqrt5)/2$. In [PowerConclusion](../../lean/PowerConclusion.lean), `RationalPower.Balance.conditional_upper` proves

$$
\mathrm{Certificate}(w,n,\varphi)\quad\Longrightarrow\quad
\mathrm{RP}(w)\le\frac{\varphi}{14}(n+1)^2+\frac{n-C(1)}2.
$$

The [definition of `rp`](../../lean/PowerBasic.lean) is the same one used for the binary lower bound. The alphabet needs decidable equality, with no size bound. The theorem `unary_certificate` supplies the data for every constant word of length at least three. Its sole class has period one and endpoint $n$, and $H=0$.

## The certificate

1. **Cover and endpoints, §1.** A template consists of $(p,e)$ and a sequence $X$. The length-$(e+1)$ block at phase $p-1$ must be absent. Each power counted by `rp` must be a length-$l$ block of some template at phase $s<p$ with $2p\le l$. Require $p>0$ and $e\le n$. Rotate each periodic representative to put a first missing phase at $p-1$. The [cover proof](../../lean/PowerCover.lean) allows overlapping covers and repeated endpoint pairs.
2. **[Rank and disappearance](CIRCUITS.md), sections 2–3.** Let $k(j)$ count intervals $[p,e)$ containing $j$. Require $k(j)\le1+b(j)$ at each order $0\le j\le n$. Take $H\le n$ with $b(j)\ge1$ before $H$, $D=C(H)$ and $A=N-D$. If $b(i)<0$ at or after $H$, require zero activity from $i$ through $n$, including any classes whose activity might start later.
3. **Prefix, sections 4–6.** Only when $3D<N$ is a [schedule](../../lean/PowerSchedule.lean) required. Partition $[0,H)$ into [segments](../../lean/PowerSegment.lean) with the prescribed reserves at their common endpoints. Start with zero and finish with a nonnegative reserve. A stage takes the pointwise two-period estimate (14). In a gap supply the old and new classes, with new periods starting at or after the gap start. The [slack alternatives](../../lean/PowerSlack.lean) are the local bounds from retaining up to three charges in §5, including the distinguished class when $5Y\le2z_j$. A gap preceding another stage starts at $s=0$ or $s\ge2$, since the end of a completed stage is the sum of two positive periods. It uses $y\le Y$ and either $Y+y\le s$ or $s+y\le X$. Empty gaps are allowed. For a final gap use $Y=X$, so the distinguished-class condition is vacuous. A truncated stage may finish the schedule.
4. **Tail, §7.** In the same case $3D<N$, [Ending](../../lean/PowerEnding.lean) requires one of three pointwise bounds. The tail is zero, bounded by one period $p\le D$ up to $A$, or bounded by $H$ up to $K$ and one period $p\le H$ from $K$ up to $A+H-K$. In the last case $H\le K$ and $2K\le A+H$. Each bound is zero after its endpoint.

## What Lean derives

For a factor of length $l$ at phase $s$, the [missing-block argument](../../lean/PowerPhase.lean) assigns $j=2p+e-1-l$. It forces $p\le j<e$ and $s<\min(p,j+1-p)$. The indices determine the word within that template. The [slot estimate](../../lean/PowerSlots.lean) bounds the number of candidate words by the midpoint charges plus a half per active interval at each order. [Summing the rank bound](../../lean/PowerActive.lean) gives a rounding cost at most $(n-C(1))/2$.

The [profile calculation](../../lean/PowerProfile.lean) derives the prefix budget and the bound on the remaining active orders. If $3D\ge N$, the [weighted charge](../../lean/PowerEnergy.lean) and [area estimate](../../lean/PowerArea.lean) suffice. Otherwise Lean proves the [stage estimates](../../lean/PowerStage.lean), the [cumulative comparison](../../lean/PowerDiscount.lean) for the modified charge, the [reserve transfer](../../lean/PowerTransfer.lean) including the discrete cut, and the [sum over the tail](../../lean/PowerTail.lean). The [two final inequalities](../../lean/PowerSquare.lean) close the [midpoint estimate](../../lean/PowerEnvelope.lean) in both regimes.

## Reproduction

Run `python3 check_certificate.py` beside this file. The script uses integer pairs in the basis $1,\varphi$ after clearing denominators. It checks equality patterns through length eight, binary words of lengths nine through thirteen up to letter exchange, and selected longer examples. The 68-letter example has successive period pairs $(4,3)$ and $(10,7)$. Here $s=7$ and the integer cut is $I=8$, so $5I<6s$ and the extra midpoint matters.

From the repository's `lean` directory, run `lake env python3 -B check.py WheelResult TraceOrders`. The named declarations are audited against `propext`, `Classical.choice` and `Quot.sound`, and the local modules undergo kernel replay.
