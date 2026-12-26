# When to pass in the adversarial last-success game

**✅ Fully Lean verified · Counterexample · Unrefereed · 26 December 2026 UTC**

[Grau Ribas, §5, Conjecture 1](https://arxiv.org/pdf/1812.05381v3#page=9) proposes passing after a success exactly when each remaining trial has conditional success probability below one half. **Both directions fail** with three trials, even for stationary Markov chains with strictly positive transition probabilities.

* The two forecasts can be $2/5$ and $43/100$, yet keeping wins with probability $51/100$.
* They can be $3/5$ and $2/5$, yet passing wins with probability $3/5$.

The [proof](PROOF.md) evaluates the decision at the next success. It also shows that two laws with identical proper marginals can require opposite first actions. A separate classification gives the switching rule for time-homogeneous binary Markov chains with interior transition probabilities.

The question concerns dependent trials. The [original independent-trial results](https://doi.org/10.1007/s13235-019-00342-y) are unaffected.

## Verification

[TurnGame.lean](../../lean/TurnGame.lean) proves both counterexamples in `TurnGame.neither_direction`. Positive integer masses represent the eight outcomes and the conditional identities use cleared denominators. The two strict preferences also hold against mixed strategies. The arbitrary-horizon extensions are written proofs.

After the [Lean setup](../../lean/README.md), run the formal and [exact finite checks](verify.py) from the repository root.

~~~sh
(cd lean && lake env python3 -B check.py TurnGame)
python3 -IBO results/turn-game/verify.py
~~~
