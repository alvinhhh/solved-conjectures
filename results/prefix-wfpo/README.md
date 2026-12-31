# How much can a fractional committee improve on a fair ranking?

[Catalogue](../../README.md) · [Proof](PROOF.md) · [Lower bound](BRANCH.md) · [Lean scope](CLIPPING.md)

**🟢 Partial Lean with computer-assisted proof · Unrefereed · 31 December 2026 UTC**

**One ranking limits what a challenger can offer every voter.** Choose a single order of the candidates. At every cutoff $k$, give the first $k$ candidates seats. The order can be chosen to meet both requirements below, even when the voters have unequal positive weights.

* **Justified representation.** If a group has at least $1/k$ of the voting weight and everyone in it approves the same candidate, at least one member approves a winner.
* **Efficiency.** Let a challenger split the $k$ seats among candidates, giving each at most one seat. At least one voter gains strictly less than $2/5$ of a seat in total weight assigned to candidates they approve. The voter may depend on the cutoff and the challenger.

[Patrick Becker and Fabian Frank, §7, p. 18](https://arxiv.org/pdf/2612.35194v1#page=18) asked whether one constant below one works for all elections. Their guarantee depends on the profile and can approach one. We use their rule for deciding when to represent new voters. We change how the rule scores candidates.

## Where the two bounds come from

The [ranking rule](PROOF.md) alternates between two choices. When too many unrepresented voters agree on a candidate, it chooses the candidate who reaches the most new voters. Otherwise it chooses by a fixed score derived from a lottery over candidates. A score choice made now can affect how many seats the rule must spend on representation later. The proof works backwards from the moment everyone has a representative to bound that cost. [Section 4](PROOF.md#4-a-rational-algorithm) gives a deterministic polynomial-time algorithm for explicit ballots with rational weights.

There is a cost even if the cutoff is known in advance. [Jin, Liu and Tao](https://arxiv.org/pdf/2608.01830v2#page=10) proved incompatibility with exact weak fractional Pareto optimality. In the [tree construction](BRANCH.md), every eligible committee at one size allows a fractional challenger to improve every voter's utility by more than $0.135568$. For these profiles, [one order attains the same limiting loss across all cutoffs](RANKING.md).

Writing $\varepsilon_*$ for the infimum of universal guarantees, the two arguments give
$$
 0.135568 <
 \max_{0<x<1} \left(\frac{x}{1-e^{-x}}-1\right)(1-x)
 \le \varepsilon_* \le \frac{2}{5}.
$$
The exact value remains open. Becker and Frank's separate question about proportional justified representation and weak Pareto optimality for integral committees is outside this result.

## Reading the proofs

The [earlier three-fifths proof](THREE.md) tracks the decline in two quantities as voters gain representation. It uses the [five-eighths argument](FIVE.md). The [two-thirds argument](TWOTHIRDS.md) gives the preliminary version of the algorithm. A shorter [proof that a universal constant exists](BASIC.md) gives $44/45$ without a numerical table. Its [first refinement](SHARPER.md) gives $8/9$. Two smaller examples illustrate the lower bound with [regular supports](LOWER.md) and [a four-by-four grid](ROOK.md).

## Verification

The [integer checker](two_fifths.py) tests the two polynomial inequalities in [§3](PROOF.md#3-polynomial-criterion). The [independent check](bernstein.py) starts from the table in the proof. For each inequality the two calculations agree on the smallest of 24,336 coefficients. The [32-interval](three.py) and [64-interval](integrate.py) checks apply to the earlier three-fifths proof.

[Lean](../../lean/ApprovalClipCert.lean) verifies the algebraic bounds and induction in a separate [thirteen-fifteenths proof](THIRTEEN.md). The [formal scope](CLIPPING.md) lists the assumptions on the input to that induction. The optimization, the derivation from ballots, the two-fifths guarantee and the lower bound remain outside Lean.

After the [Lean setup](../../lean/README.md), run the following commands from the repository root. The Python checks use only the standard library.

```sh
(cd lean && lake env python3 -B check.py ApprovalClipCert)
cd results/prefix-wfpo
python3 -IB two_fifths.py
python3 -IB bernstein.py
python3 -IB three.py
python3 -IB integrate.py
python3 -IB branch.py
for f in verify.py ninths.py interval.py design.py thirds.py five.py
do
  python3 -IB "$f" || exit 1
done
```
