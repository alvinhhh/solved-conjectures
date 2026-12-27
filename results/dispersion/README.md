# Discrete dispersive orders and the binomial cutoff

**🟡 Partial Lean · Unrefereed · 27 December 2026 UTC**

A transitive comparison on the discrete laws of [Eberl and Klar](https://doi.org/10.30757/ALEA.v22-34) that agrees with classical dispersive order whenever the first CDF range is contained in the second must agree with it everywhere. The proposed sum of gaps in [§6](https://arxiv.org/html/2406.02124v3#S6) fails transitivity. Three uniform laws on 3, 4 and 7 points suffice when the indices denote cumulative probabilities. A separate example covers the individual-mass reading.

The [proof](PROOF.md) also answers the weak-limit question. If the discrete $\wedge$ comparison holds eventually and either weak limit is atomless, the limits are classically ordered. Conversely, every classically ordered pair can be approximated by ordered empirical laws. The rank adjustment argument builds on the one-sided matching in [Eberl's dissertation, pp. 180–181](https://publikationen.bibliothek.kit.edu/1000148810/149051301#page=190).

## Which laws compare?

For the $\wedge$ order, the exact geometric criterion adds six pairs to the sufficient region on the grid of hundredths in [Figure 10](https://alea.impa.br/articles/v22/22-34.pdf#page=27). Distinct Poisson laws are incomparable.

For the symmetric binomials in [Supplement B.1](https://alea.impa.br/articles/v22/22-34%20-%20Supplementary%20Material.pdf#page=36), with sample sizes $m<n$, the sharp leading threshold for $n/m$ is

$$
c_*=\frac{\log 2}{(5/3)\log 2-\log 3}=12.23927799\ldots .
$$

For every fixed $\eta>0$ and all sufficiently large $m$, comparison fails below $c_*-\eta$ and holds above $c_*+\eta$. Section 5 gives an exact finite test. Sections 6–7 extend the cutoff to unequal biases in compact subintervals of $(0,1)$ and determine the best uniform additive correction to the upper bound. At the limiting additive constant, varying the biases with $m$ can still produce failures.

## Verification

[Dispersion.lean](../../lean/Dispersion.lean) proves rigidity under the inverse-CDF and perturbation hypotheses, checks the finite failures for both readings of the sum rule and proves a general tail obstruction. The [written proof](PROOF.md) verifies the hypotheses for the intended laws, including Poisson tails, and supplies the limit, geometric and binomial arguments. See the [Lean instructions](../../lean/README.md) for replay.

The [finite tests](verify.py), [unequal-bias checks](biased.py) and [rational enclosures for the optimal correction](peak.py) use only the Python standard library. From this directory run

```sh
python3 -IB verify.py
python3 -IBO verify.py
python3 -IB biased.py
python3 -IBO biased.py
python3 -IB peak.py
python3 -IBO peak.py
```
