# Independent finite check of the neighboring-record tie obstruction

`parallel.py` is a standalone Python standard-library checker of the finite
exclusion in [TIES.md](TIES.md). Its mathematical inputs are the necessary
divisibility test (1), its stated prime-power consequences, and the comparison
bounds in [CROSSING.md](CROSSING.md). It uses exact
integers and rational numbers throughout.

The full computation excludes every candidate tie with
$1\leq k\leq10015$ and every order $n>k$. Combined with the lower-bound
argument below, this excludes every neighboring tie at every order
$n\leq10^8$. This computation does not address uniqueness at arbitrary larger
orders, and does not independently prove the mathematical inputs just named.

## Exhaustion argument

For $k\geq6$, put $M=2k+2$. A tie must have

$$
 L=\max\{2k+2,\ k^2-2k\lfloor\log_2(k+1)\rfloor\}
 \leq n\leq U=k(k+1)-1.
$$

This broad interval contains the interval allowed by the comparison bounds.
In particular, $n\geq M$. Write $d=M-i$, so the required congruence is
$n\equiv d\pmod {p^{E(p,a,i)}}$. For a tested exact prime power
$p^a\parallel n$, the stated bound $E(p,a,i)\geq i/3$, together with

$$
 0<n-d<n\leq U,\qquad p^{E(p,a,i)}\mid n-d,
$$

shows that it is enough to inspect
$1\leq i\leq\min\{k+2,3\operatorname{bitlength}(U)\}$. The factor
$3^1\parallel n$ is the stated exception and needs no witness. The cutoff
is at most 81 in this computation.

The implementation factors each integer from 1 through 20031 once, using a
smallest-prime-factor sieve. For each row, it retrieves the factorizations of
the permitted offsets $M-i$. An exact prime power of a possible tie must
occur among these factors with its exact exponent, with two special rules:

- The power 3 is always an option.
- Whenever an offset is divisible by 9, the power 9 is an option in addition
  to the exact power of 3 in that offset.

These rules are precisely the prime-power consequences stated in TIES.md.
No factorization of a large candidate order is needed to construct the lists.

Before retaining a prime-power option, the checker requires that at least one
of its witness progressions contain an integer in $[L,U]$ having the exact
valuation $a$. This is a necessary condition even without the other prime
factors. The first progression member at least $L$ is computed with integer
ceiling division. All exponents satisfy $E\geq a$. If that member has an
extra factor of $p$, then either the entire progression does, or its next
member has the correct valuation; this distinction is checked exactly.
Progressions contained in a weaker retained progression for the same prime
power are redundant and are removed.

Every possible tie order is consequently a product obtained by taking either
1 or one retained exact power for each prime. To enumerate those products,
the program divides the prime groups into two halves and forms the products
in each half. A half product exceeding $U$ cannot contribute and is
discarded. It sorts one half and, for each product $a$ of the other half,
uses binary search to visit every product $b$ in

$$
 \left\lceil L/a\right\rceil\leq b\leq\left\lfloor U/a\right\rfloor.
$$

Each prime belongs to exactly one half, and each nonidentity choice is an
exact power of that prime. Unique factorization therefore gives a unique
pair for each candidate order; no candidate can be missed by this pairing.
The checker finally tests the actual candidate against the retained witness
congruences for every one of its exact prime powers. There are no survivors.

This is a meet-in-the-middle divisor enumeration, with a separate
prime-power feasibility filter. It does not loop over all integers in the
large broad intervals.

## Small indices and orders through $10^8$

For $1\leq k\leq5$, the script computes the exact rational comparison
$F(n,k)$ in CROSSING.md (1) by truncated formal power series. It handles
the exponent $-1$ by generalized binomial coefficients. All 55 comparisons
with $k+1\leq n\leq k(k+1)$ are nonzero; the first positive orders are
2, 4, 7, 12 and 17. For $n\geq k(k+1)$, the positive correction term in
that same formula gives a strict positive sign. Thus these five indices are
covered at every order, including orders below $2k+2$.

For the remaining row coverage, write
$h_k=H_{k+1}-1$ and $f(k)=k^2-2kh_k$. The bound
$h_k\leq k/2$ gives

$$
 f(k+1)-f(k)
 =2k+1-2h_k-\frac{2(k+1)}{k+2}
 \geq \frac{k(k+1)}{k+2}>0.
$$

At $k=10016$, the dyadic harmonic bound gives

$$
 f(10016)\geq10016^2-2\cdot10016\cdot13
 =100059840>10^8.
$$

The comparison lower bound therefore rules out every $k\geq10016$ in a
row of order at most $10^8$. This is an analytic tail argument, not a
claim that those higher indices were enumerated.

## Reproduction and results

Run both commands in this directory.

```sh
python3 -IB parallel.py
python3 -IBO parallel.py
```

Each full run checks these totals.

| Quantity | Result |
| --- | ---: |
| Enumerated indices | 6 through 10015 inclusive |
| Pairs in the broad intervals | 1,264,758,794 |
| Products reaching the final congruence test | 856 |
| Largest single stored half-product list | 128 |
| Necessary-test survivors | 0 |
| Exact comparisons for indices 1 through 5 | 55 |
| Direct reference pairs for indices 6 through 60 | 18,860 |
| Reference interval products | 35 |

The 856 products are counted after the individual progression-feasibility
filter. This is a different counting stage from the 4,052 products reported
in TIES.md. The broad-interval pair count agrees.

Every normal run also performs the small reference check. For every integer
in the broad intervals for $6\leq k\leq60$, a separate trial-division
routine checks membership in the permitted-prime-power product set. This
set must equal the meet-in-the-middle enumeration, including multiplicity
checks. A second direct scan applies the necessary congruence test with
every witness index $1\leq i\leq k+2$, without the cutoff, offset sieve,
or progression simplification. Its survivors must equal the final survivors
of the main enumeration. These tests cover 18,860 integer pairs and found no
survivors. They check the enumeration and arithmetic; the analytic
divisibility theorem remains an input.

The failure test deliberately removes the genuine candidate $n=30$ from
the product enumeration at $k=7$:

```sh
python3 -IB parallel.py --negative-fixture
python3 -IBO parallel.py --negative-fixture
```

Both commands should exit with status 1 and print

```text
FAIL: product enumeration mismatch at k=7 (deliberately corrupted fixture)
```

Thus the enumeration check and failure path remain active under optimization.
No correctness check uses `assert`. The negative fixture is a test of
detection, not a modified mathematical computation.

For a short run, use `--self-test`. For a restricted interval of indices,
use `--first-k` and `--last-k`. A restricted run explicitly reports
`"full_claim": false`; it does not certify the full finite range. A complete
run reports `"full_claim": true` only after every row from 6 through 10015
has finished successfully.

The optional `--max-seconds` argument sets a time limit between 0 and 3,600 seconds, exclusive of 0. Its default is 600. An expired limit returns status 2 with `INCOMPLETE`.
