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

## Sequential Phragmén and ballot length

For sequential Phragmén, [three approvals per ballot suffice for weak Pareto optimality at every prefix](SHORT.md); four can fail for every tie policy. The same proof gives the exact fractional-gain suprema for lengths one, two and three. More generally, with at most $d$ approvals per ballot, [the largest integral common gain is $\lfloor(d-1)/3\rfloor$](RATE.md). A [uniform fractional bound](UNIFORM.md) gives $G<(d-1/4)/3$, with stronger bounds in each residue class. The matching integral examples have [polynomial-size witnesses](SIZE.md); this is an existence bound, with no algorithmic claim. The unrestricted existence question for a ranking combining prefix-PJR and prefix-wPO remains open.

With exactly $d=3s,3s+1,3s+2$ approvals per ballot, a [fractional separation](SEPARATION.md) gives one same-size fractional challenger common gain at least $s-1/2+\lambda/2$, $s+2\lambda$, $s+4\lambda$, respectively, for an absolute $\lambda>0$ and every integer $s\ge1$. The prefix committee is forced for every tie policy. Thus for every $d\ge3$ the fractional supremum exceeds the [integral maximum](RATE.md) by an absolute positive amount, uniformly in $d$.

The [polynomial-size separation](POLYNOMIAL.md) uses $O(s^5)$ candidates and $O(s^{10}\log(2s))$ equal voters. For $d=3s+1$ it also gives a sharp integral common gain of $s$ with these size bounds, improving the earlier [integral witness bounds](SIZE.md). These are existence bounds on election size; no polynomial-time construction algorithm is claimed. Both supplements remain outside Lean.

## Verification

The [integer checker](two_fifths.py) tests the two polynomial inequalities in [§3](PROOF.md#3-polynomial-criterion). The [independent check](bernstein.py) starts from the table in the proof. For each inequality the two calculations agree on the smallest of 24,336 coefficients. The [32-interval](three.py) and [64-interval](integrate.py) checks apply to the earlier three-fifths proof.

The [full Lean eight-ninths proof](../../lean/ApprovalAnswer.lean) answers the existence question positively: one ranking satisfies justified representation at every prefix, and every same-size fractional challenger gives some voter a gain at most $8/9<1$. It includes the supporting minimax construction, the passage from ballots to the ranking, and the efficiency comparison for positive real voter weights. Empty ballots are included. `ApprovalBound.all_prefixes` is the weighted statement; `ApprovalBound.prefix_jr_wfpo` gives equal voters with explicit integer quotas. The [finite proof](FINITE.md) explains the rational potential. The 14 new modules register 85 theorems.

The stronger two-fifths guarantee, its rational polynomial-time algorithm, the lower bound and the ballot-length results above remain outside Lean. The green badge covers this combined scope. The earlier [thirteen-fifteenths modules](../../lean/ApprovalClipCert.lean) and their [conditional scope](CLIPPING.md) are retained.

After the [Lean setup](../../lean/README.md), run the following commands from the repository root. The Python checks use only the standard library.

```sh
(cd lean && lake env python3 -B check.py ApprovalAnswer)
(cd lean && lake env python3 -B check.py ApprovalClipCert)
cd results/prefix-wfpo
python3 -IB two_fifths.py
python3 -IB bernstein.py
python3 -IB short_ballots.py
python3 -IB three.py
python3 -IB integrate.py
python3 -IB branch.py
for f in verify.py ninths.py interval.py design.py thirds.py five.py
do
  python3 -IB "$f" || exit 1
done
```
