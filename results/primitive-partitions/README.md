# Primitive partitions with prescribed sum

[Catalogue](../../README.md) · [Proof](PROOF.md) · [Count](COUNT.md) · [Exceptions](FREQUENCY.md) · [Conjugacy classes](CLASSES.md) · [Lean scope](FORMAL.md)

**🟢 Partial Lean with computer-assisted proof · Unrefereed · 31 December 2026 UTC**

The four parts $2+3+5+7$ sum to 17. No one of them divides another. At 18 the best you can do is three parts, for example $5+6+7$. At 19 four parts are possible again, with $3+4+5+7$. How much can the requirement to spend the last unit cost? **At most one part**, for every total that has a primitive partition.

[Bratotini and Lewinter, *Tripartitions of Natural Numbers*, §VI](https://ijeijournal.com/papers/Vol13-Issue1/13012325.pdf#page=3) ask for the number $g(N)$ and longest length $h(N)$ of partitions of $N$ into at least two distinct positive integers, no one dividing another. The condition on the number of parts appears on p. 24. We take $h(N)=0$ if no such partition exists.

* [The maximum length](PROOF.md) differs by at most one from the optimum with a sum **budget** at every admissible $N$. For $N\ge3349$ a test on 23 consecutive integer weight values, keeping multiplicities, decides the answer. It is needed only within 11 units of the minimum possible sum. The algorithm takes polynomial time in the number of input bits.
* [The count](COUNT.md) satisfies $\log g(N)\sim2\sqrt{K(1)N}$ with an effectively approximable positive constant. The result holds with a fixed positive weight per part.
* [Frequency of exceptions](FREQUENCY.md) gives a positive computable constant for the number of $N\le x$ where the exact optimum falls short of the budget optimum. This number has order $\sqrt x$.
* [Finite transformation classes](CLASSES.md) gives the corresponding finite formulas for [Araújo, Konieczny and Malheiro, Problem 8.1](https://arxiv.org/pdf/1301.1568v3#page=39) and their logarithmic growth for full and partial maps.

## Finite formulas

Let $E$ consist of the pairs $\{i,j\}$ with $1\le i<j\le N$ and $i\mid j$. For $D\subseteq E$ let $V(D)$ be its set of endpoints. Form
$$
 F_N(u,q)=
 \sum_{D\subseteq E}(-1)^{|D|}
 \prod_{i\in V(D)}u q^i
 \prod_{i\in[1,N]\setminus V(D)}(1+u q^i).
$$
An arbitrary subset contributes once for each choice of marked edges inside it with alternating signs, so it survives exactly when primitive. Thus for $N\ge1$
$$
          G_N(u)=[q^N]F_N(u,q)-u,\qquad
          g(N)=G_N(1),\qquad h(N)=\deg G_N.
$$
Here we assign degree zero to the zero polynomial solely for the last formula. The subtraction removes the singleton. For example $G_{19}(u)=8u^2+3u^3+u^4$. The only four-part set is $\{3,4,5,7\}$. The three triples are $3+5+11$, $4+6+9$ and $5+6+8$. The last of these is missing from [Example 1 on p. 25](https://ijeijournal.com/papers/Vol13-Issue1/13012325.pdf#page=3).

The unweighted sequence including the singleton already appears as [Gus Wiseman's A303362](https://oeis.org/A303362), which also contains an earlier algorithm by Andrew Howroyd. The finite inclusion-exclusion formula is elementary. The count result here concerns growth at a prescribed total.

## Verification

[Lean](../../lean/PrimitiveHeight.lean) proves the maximum-length rule for a given row representation and cutoffs, including the exchanges and the fallback that drops one part. The [formal statement](FORMAL.md) lists the hypotheses. The derivation of the row data, the numerical cutoff, small totals, enumeration and asymptotics are proved separately in writing or by finite computation.

After [setting up Lean](../../lean/README.md) run `(cd lean && lake env python3 -B check.py PrimitiveHeight)` from the repository root. Run the following commands in this directory.

Use Python 3.10 or later with the standard library.

~~~sh
python3 -B verify.py
python3 -OB verify.py
python3 -IB height_checks.py
python3 -B verify.py 3349
~~~

With a positive integer argument the [program](verify.py) returns the exact maximum length. The interpreter's limit on decimal conversion may restrict extremely long inputs and outputs. With no argument it checks the two bounded calculations in PROOF.md, reconstructs its finite lookup table, tests arithmetic cutoffs and compares small counts with direct enumerations. It does not approximate the limiting constants or certify the asymptotic proofs.

An [independent calculation](height_checks.py) checks all 3,414 bounded constructions, the cutoff, the classification of the short first row and the exchange tests on all 24 residue classes. It checks the construction of a sufficiently long partition. The exhaustive exclusions in the small lookup table use the search below.

### Checking the finite lookup table

The table records exactly the positive excesses $d<w_{K+1}$ at which no $K$-part solution exists, for $2\le K\le54$. The finite check first tries replacing one part by one or two parts by two, preserving the cardinality. Only successful constructions are accepted this way. For every remaining instance it exhausts the following possibilities.

Start with the row sizes $r_m^0$ in the cheapest $K$ slots, and charge $b$ per part, as in PROOF.md. Changing the size of row $m$ from $r_m^0$ to $r$ costs
$$
  m(3^r-2^r-3^{r_m^0}+2^{r_m^0})-b(r-r_m^0)\ \ge 0.
$$
Each addition costs its slot weight minus $b$, each removal $b$ minus its weight. Summed over rows of total size $K$, this charge and the excess above the canonical rows must total $d$. No selected slot can cost more than $b+d$, so the rows and sizes considered are sufficient.

Within a row of size $r$ all entries in increasing order of the exponent of 3 have the form $m2^{r-1-i+u_i}3^{i+v_i}$ for $0\le i<r$, with nonnegative $u_i$ weakly decreasing and nonnegative $v_i$ weakly increasing. This is exactly the condition for strict decrease of the full exponents of 2 and strict increase of those of 3. Each excess over the corresponding canonical entry is nonnegative and fits in the residual budget. The search enumerates those exponents, rejects cross-row comparabilities and checks the total number of parts and the remaining excess. Thus the unsuccessful cases in this final search prove exclusion.
