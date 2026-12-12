# The order-three state bound

Let $S_3$ consist of words uniquely determined by their scattered subword counts through length three. Let $\mathrm{LL}_3$ consist of the lexicographically first word in each class for those counts. Fix a finite linearly ordered alphabet with at least two letters.

For either language, at every $n\ge323$ the following lower bound applies to the number of states of any finite automaton, even nondeterministic, required to agree with the language at length $n$ and free to behave arbitrarily at other lengths.

$$
\frac{n^3}{128\cdot160^3}.
$$

The same bound holds for the number of vertices in a single layer of any layered graph that reads one letter per edge and recognizes the required length-$n$ words. For truncated residuals take $n=\min(t,H-t)$. A deterministic automaton correct through horizon $H$ satisfies the state bound with $n=H$.

## The cut

Set $B=\lfloor(n-3)/80\rfloor$. The cut is after $40B+2$ letters. The [construction in §6](HIGHER.md#6-a-cubic-bound-at-a-single-cut) gives pairs of words $(x_a,y_a)$ with this common prefix length. Every concatenation $x_a y_b$ has length $n$. Each diagonal word $x_a y_a$ is a singleton. For $a\ne b$ at least one of $x_a y_b,x_b y_a$ has a lexicographically smaller equivalent word. Thus two diagonal paths cannot use the same vertex at the cut. If they did, swapping their suffixes would accept both mixed words.

[The formal family](../../lean/CubicFamily.lean) uses only denominators $B/4\le h\le B$ and keeps exactly $\lceil B/8\rceil$ phases per reduced slope. The stored phase index $v$ represents numerator $2v$. This subfamily already has at least $B^3/128$ members. The Lean indices start at zero. Shifting the centered moment index by $8B$ adds $8B\sum_i P_i$ to the linear moment, so the same three moment equalities apply.

## Formal statements

[Sections 6–7](HIGHER.md#6-a-cubic-bound-at-a-single-cut) correspond to the declarations in [CubicAnswer](../../lean/CubicAnswer.lean), in namespace `BinomialRows.Cubic`.

* `cubic_layer` and `cubic_nfa` use `Between n L`. On all length-$n$ words the accepting predicate must include all singletons and exclude all nonminimal words. Its behavior at other lengths is unrestricted. The written argument also gives a version requiring these inclusions only on the chosen binary subalphabet.
* `cubic_rows` and `cubic_single_rows` concern the literal truncated residuals. `cubic_dfa` and `cubic_single_dfa` cover agreement through the full horizon.
* [CubicMoments](../../lean/CubicMoments.lean) proves both directions of the three-moment characterization. [CubicCross](../../lean/CubicCross.lean) proves rigidity on the diagonal and rejection after mixing. [CubicRows](../../lean/CubicRows.lean) lifts the singleton test to larger alphabets.

Run `lake env python3 -B check.py CubicAnswer` from the Lean directory. For a finite check, run `python3 -B check_cubic.py` from this directory. It computes the four changed ranks by modular inversion and counts every scattered binary pattern of length at most three directly. It tests every parameter pair at the selected lengths with $B\le10$, then deterministic samples on two larger grids.

These declarations establish the cubic estimates of Theorem 2. The higher-order bound of Theorem 1 is separate.
