# Maximum minimum utility in the fashion game

[Catalogue](../../README.md) · [Main proof](PROOF.md) · [Lean](../../lean/FashionAnswer.lean)

**✅ Fully Lean verified · Main classification · Unrefereed · 27 December 2026 UTC**

[Goto and Sano, §4](https://arxiv.org/pdf/2612.25267v1#page=11) ask which nonpositive optimum occurs on complete multipartite graphs and how the complexity changes with the number of actions. Each conformist wants neighbors taking the same action. Each rebel wants neighbors to choose an action different from the rebel’s own. The objective is to maximize the least payoff in a single profile.

The criterion applies to every type assignment on graphs with at least three nonempty parts and at least two available actions. It includes cocktail party graphs.

With at least one conformist, three actions suffice to attain every feasible threshold for any action budget of at least three. This is sharp even when the optimum is nonpositive. On $K_{1,3,4}$ with exactly three conformists in the last part and none elsewhere, the optimum is $-1$ with two actions and $0$ with three or more. [Goto and Sano, Example 3.6(b)](https://arxiv.org/pdf/2612.25267v1#page=5) use the same graph with one conformist and obtain positive optima $1$ and $2$.

Use the [integer tests](PROOF.md) first at $1$ to detect a positive optimum. When every player is a rebel and at least three actions are available, give one part its own action and split the remaining players by a maximum cut. Each remaining player gains at least one from the dedicated part, and each player in that part earns its degree. With two actions the same one-dimensional test applies at $1$.

If the optimum is nonpositive, test $0$ and $-1$. A pass at zero gives $0$. Otherwise a pass at $-1$ gives $-1$, and two failures give $-2$. With three actions the criterion uses three interval constraints for each choice of global totals and one admissible pattern per part. The algorithm processes the patterns by dynamic programming. Two actions have a separate one-dimensional test.

## Input models

The [main proof](PROOF.md) gives polynomial evaluation for an explicit graph with a conformist, and NP-completeness in the all-rebel case with variable action bound and threshold. This hardness result uses nearly equal parts and a positive threshold. For [binary-encoded part sizes](binary/PROOF.md), even with a conformist, every fixed action count at least two and fixed threshold at least $-1$ gives a weakly NP-complete decision problem.

## Separate results for equal parts

The [equal-part analysis](balanced/PROOF.md) and [interval extension](balanced/INTERVALS.md) study all-rebel instances. For $m$ parts of size $s$ and $m/2\le k<m$, the minimum defect is
$$
D_k(m,s)=10s/17+\Theta\left(1+s(1-k/m)^{\log_{10}4}\right).
$$
The corresponding utility is $(m-1)s-2D_k(m,s)$. [ElonSG](https://the-omega-institute.github.io/trureturing-mdbook/Problems/goto-sano-four-part-all-rebel.html) proved the four-part three-action formula. [Hoogendijk](https://github.com/TomaszHoogendijk/lean-proofs/blob/05ac636011a59e75fdf4ffab8bad7e5014272fb1/fashion-game-palomar/README.md) covers every equal-part three-action value and the entire $m=2k-2$ value in Theorem 3. The supplements concern ordinary colorings. The full positive optimum on arbitrary unequal all-rebel instances has no general formula here.

## Formal scope

[The Lean statements](../../lean/FashionAnswer.lean) use individual players. For nonempty parts, minimum degree at least two, and at least two actions, `best_exists` proves existence and uniqueness of the optimal value. `classification` gives the positive, zero, −1 and −2 alternatives. `complete_test` handles all integer thresholds when a conformist is present and all thresholds up to one otherwise. `three_actions` gives the compression result and `sharp` proves the example. The complexity results and the equal-part asymptotics have written proofs.

## Checks

~~~sh
python3 -IB verify.py
(cd binary && python3 -B check.py)
(cd balanced && python3 -B check.py && python3 -B check_intervals.py)
~~~
