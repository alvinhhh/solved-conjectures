# Automaticity of binomial representatives

[Catalogue](../../README.md) · [Order two and the sample tables](PROOF.md) · [Higher orders](HIGHER.md) · [Cubic bound](CUBIC.md) · [Finite counting proof](EXACT.md) · [Formal theorems](../../lean/RowsBounds.lean) · [Finite checks](verify.py)

**🟡 Partial Lean · Unrefereed · 12 December 2026 UTC**

Lean verifies the quintic lower bounds at order two for every alphabet of size at least three and the deterministic upper bounds at every positive order. At order three it also verifies the cubic lower bound over every finite ordered alphabet with at least two letters. Both named examples now have upper and lower bounds in Lean. The general higher-order estimate still uses a written construction.

## Question

Two words are $k$-binomially equivalent if they contain equally many scattered occurrences of each pattern of length at most $k$. Let $L$ consist of the lexicographically least word in each class over a fixed ordered alphabet of size $q$. How many states must a deterministic finite automaton have to agree with $L$ on every input of length at most $H$? There is no restriction on longer inputs. Write $D_L(H)$ for this minimum.

Marie Lejeune, Michel Rigo and Matthieu Rosenfeld ask for a characterization **or estimates** in [*On the binomial equivalence classes of finite words*, §6, pp. 19–20](https://arxiv.org/pdf/2001.11732v1#page=20) and the [journal manuscript, p. 22](https://orbi.uliege.be/bitstream/2268/249124/1/LejeuneRigoRosenfeld-ijacVersion2.pdf#page=22). See also [Lejeune's thesis, §2.6, pp. 49–50](https://orbi.uliege.be/bitstream/2268/259266/1/PhDThesis_LejeuneMarie.pdf#page=73) for the precise state-count definition and [Rigo, slide 52](https://orbi.uliege.be/bitstream/2268/249592/1/Rigo.pdf#page=52) for the larger-alphabet question. The two numerical examples are ternary order two and binary order three.

## Answer

For the two examples we obtain

$$
\begin{aligned}
(q,k)=(3,2)&:\qquad \lfloor H/204\rfloor^5\le D_L(H)\le1+(H+1)^2(H^2+1)^3 &&(H\ge612),\\
(q,k)=(2,3)&:\qquad \frac{H^3}{128\cdot160^3}\le D_L(H)\le1+(H+1)(H^2+1)(H^3+1)^2 &&(H\ge323).
\end{aligned}
$$

The [cubic lower bound](CUBIC.md) also holds at order three for larger alphabets, for the language of words alone in their classes, and even for nondeterministic automata tested only at length $H$. The quintic lower bound holds for every $q\ge3$ at order two. For every fixed $q\ge2$ and $k\ge3$ we prove

$$
D_L(H)=\Omega_{k,q}\left(
\left(\frac{H^{2k-3}}{(\log H)^{k(k-1)/2}}\right)^{q-1}
\right).
$$

All these state counts are bounded above by polynomials for fixed $q,k$. The exact exponents remain open here.

The authors also count distinct **rows**. A row records which suffixes of length at most $H-t$ turn a given prefix of length at most $t$ into a member of $L$. Every lower bound above also holds for the number of rows with $H$ replaced by $m=\min(t,H-t)$. The ternary bound is $\lfloor m/102\rfloor^5$ for $m\ge306$. The upper bounds use $t$ in place of $H$. [Section 8](PROOF.md#8-the-two-sample-tables) gives exact checks of the published examples and a convention that reproduces them.

## How the bounds arise

At order two, two copies of the least letter divide a ternary word into three parts. A smaller equivalent word must distribute letters among those parts while preserving a single remaining ordered-pair count. Two thresholds for this count recover five independently chosen integers from the row.

At higher orders, rounded polynomial positions give many words uniquely determined by their scattered counts. Recombining segments of accepting paths would accept too many words if the automaton had too few states. A separate construction for binary order three removes the logarithmic loss by exhibiting pairs of incompatible paths at one cut.

## Earlier work

The row lower-bound method is already in the question. For background on automaticity see [Shallit and Breitbart](https://www.sciencedirect.com/science/article/pii/S002200009690046X). [Lejeune, Rigo and Rosenfeld, Proposition 13](https://arxiv.org/pdf/2001.11732v1#page=10) give the order-two class growth $\Theta(n^{q^2-1})$ at fixed length. [Nilforoushan and Parvaresh, Theorems 6.2 and 7.12](https://arxiv.org/pdf/2609.23106#page=12) recover this and prove growth $\Theta(n^9)$ for binary order three. These results cover the counting part of the two upper bounds. A count of different classes need not give that many different rows. [Angal et al., Theorem 1.2](https://arxiv.org/pdf/2610.41110v1#page=3) prove a reconstruction theorem for exact polynomial supports. The [higher-order proof](HIGHER.md) uses their moment argument with rounding.

Searches of the original manuscripts, citing work, preprints and public solution repositories through 12 December 2026 UTC found no prior bounds matching the distinguishable families or the entropy estimate. Citation indexes and repository searches have incomplete coverage. No priority claim is made for class counting, polynomial-support reconstruction or standard automata methods.

## Verification

[RowsPatterns](../../lean/RowsPatterns.lean) defines scattered counts recursively, including the empty pattern. [RowsBounds](../../lean/RowsBounds.lean) connects this definition to [the ternary argument](../../lean/RowsAnswer.lean). The following declarations are in the `BinomialRows` namespace.

- `quintic` and `state_lower` prove the order-two lower bounds for every finite linear order with at least three letters. [RowsRestriction](../../lean/RowsRestriction.lean) proves that every increasing embedding preserves the least-representative test at any positive order.
- [RowsMachine](../../lean/RowsMachine.lean) gives a deterministic automaton for every nonempty finite ordered alphabet, positive order and horizon, including horizon zero. `machine_correct` proves agreement through the horizon. `row_upper` and `state_upper` use [the product bound](../../lean/RowsProfiles.lean) of §7.
- `ternary_row_upper` and `ternary_state_upper` use [two letter counts and three pair counts](../../lean/RowsFixed.lean). [RowsBinary](../../lean/RowsBinary.lean) proves `binary_row_upper` and `binary_state_upper` from the counts of $0,01,001,011$ at fixed length.
- [CubicAnswer](../../lean/CubicAnswer.lean) proves the order-three lower bounds for rows, deterministic and nondeterministic automata, and a layer of a graph. The [construction](CUBIC.md) uses a common cut. The formal inclusion hypotheses for the general language variant apply to every word of the chosen length.
- [WeightedAnswer](../../lean/WeightedAnswer.lean) proves the finite reduction for rows and both types of automaton from a family of samples satisfying the stated bounds. The [finite counting proof](EXACT.md) constructs the samples for general orders in writing.

The combined check covers 62 modules and 202 named declarations. The pinned build uses Lean 4.35.0 with [these dependencies](../../lean/lake-manifest.json) and permits only `propext`, `Classical.choice` and `Quot.sound`. Follow the [setup instructions](../../lean/README.md) and run from the Lean directory

```sh
lake env python3 -B check.py RowsBounds CubicAnswer WeightedAnswer
```

From this result directory run

```sh
python3 -B verify.py
python3 -B check_cubic.py
python3 -B check_weighted.py
```

The first script checks every binary word through length 15 and every ternary word through length 9, computes the two tables in two ways and tests the constructions at finite parameters. It also checks padded automata and ordered subalphabets by enumerating scattered positions at orders one through four. The universal estimates do not depend on these computations. The all-orders asymptotic lower bound, the binary-only inclusion variant for the cubic construction, the separate order-two singleton argument and the alternative table convention remain written. The other two scripts test the cubic family and the finite counting inequalities.
