"""Exact, deterministic checks for PROOF.md and UNIQUE.md. Standard Python 3."""
from fractions import Fraction
from itertools import combinations, product
from math import comb, prod


def check(condition, detail):
    if not condition:
        raise AssertionError(detail)


def dot(x, y):
    return sum(a * b for a, b in zip(x, y, strict=True))


def profiles(sizes):
    return product(*(range(size + 1) for size in sizes))


def compare(sizes, quota, vectors):
    """Keep identities fixed. A profile counts subsets within equal-weight blocks."""
    reference = vectors[0]
    check(all(len(w) == len(sizes) for w in vectors), "wrong vector length")
    check(all(min(w) > 0 for w in vectors), "nonpositive weight")
    check(len(set(vectors)) == len(vectors), "duplicate vector")
    tested = winning = subsets = winning_subsets = 0
    for x in profiles(sizes):
        outcome = dot(x, reference) >= quota
        for w in vectors[1:]:
            check((dot(x, w) >= quota) == outcome, (x, reference, w))
        mult = prod(comb(n, k) for n, k in zip(sizes, x, strict=True))
        tested += 1
        winning += outcome
        subsets += mult
        winning_subsets += mult * outcome
    check(subsets == 2 ** sum(sizes), "incomplete coverage")
    check(tested == prod(n + 1 for n in sizes), "missing profiles")

    # For each pair of proposed distinct types, reserve the tested voters.
    # A witness is a coalition for which adding exactly one of them wins.
    for i, j in combinations(range(len(sizes)), 2):
        left = list(sizes)
        left[i] -= 1
        left[j] -= 1
        lower, upper = sorted((reference[i], reference[j]))
        check(any(quota - upper <= dot(x, reference) < quota - lower
                  for x in profiles(left)), ("equivalent types", i, j))
    print(f"  {len(vectors)} assignments, {winning}/{tested} winning profiles,"
          f" {winning_subsets}/{subsets} winning subsets, {len(sizes)} types")
    return tested, winning


def check_light_bounds(a, b, u, v):
    """Check the tight losing average, including the within-block exchange condition."""
    q = a * b
    check(0 < u < a and 0 < v < b, "no exchange available")
    check(u * b + v * a == q - 1, "losing profile weight")
    coefficient = Fraction(u, a) + Fraction(v, b)
    check(1 / (1 - coefficient) == q, "quota lower bound")


def family(r, passer=False, initial=False):
    m = 2 * r
    a, b = 2 * m + 1, 2 * m + 3
    q, h = a * b, (m + 1) * a
    check_light_bounds(a, b, m, m + 2)
    small = tuple(h + 2 * j - 1 for j in range(1, r + 1))
    if initial:
        check(r == 3 and not passer, "alternate instance parameters")
        small = (83, 92, 94)
    extra = (q,) if passer else ()
    sizes = (a, b) + (1,) * (m + int(passer))
    vectors = []
    for bits in product((0, 1), repeat=r):
        low = tuple(x + bit for x, bit in zip(small, bits, strict=True))
        high = tuple(q - x for x in reversed(low))
        w = (b, a) + low + high + extra
        check(dot(sizes, w) == (r + 2 + int(passer)) * q, "total weight")
        check(all(w[2 + i] + w[2 + m - 1 - i] == q for i in range(r)),
              "pair weights")
        vectors.append(w)
    check(len({tuple(sorted(w)) for w in vectors}) == 2 ** r, "same multiset")
    if r >= 3:
        check(len(vectors) > len(sizes) - 2, "not a counterexample")

    # Once equality fixes the light weights, derive all possible single-heavy
    # weights directly from the outcomes, without assuming the progression.
    lights = {x * b + y * a for x, y in profiles((a, b))}
    reference = vectors[0][2:2 + m]
    bounds = []
    for w in reference:
        lower = max(q - s for s in lights if w + s >= q)
        upper = min(q - 1 - s for s in lights if w + s < q)
        bounds.append((lower, upper))
    for i in range(r):
        lo, hi = bounds[i]
        lo2, hi2 = bounds[m - 1 - i]
        check(lo + lo2 == q - 1 and hi == lo + 1 and hi2 == lo2 + 1,
              ("independent unit", i, bounds))
    print(f"r={r}, passer={passer}, alternate={initial},"
          f" n={sum(sizes)}, q={q}, sum={dot(sizes, vectors[0])}")
    return compare(sizes, q, vectors)


def unique():
    sizes = (5, 7, 2, 1)
    first, second = (7, 5, 16, 19), (7, 5, 17, 18)
    q = 35
    print("Unique minimum sum, n=15, q=35, sums 121 and 122")
    compare(sizes, q, (first, second))
    check_light_bounds(5, 7, 2, 4)
    check(dot(sizes, first) == 121 and dot(sizes, second) == 122, "sums")
    check(first[3] > second[3], "no decrease in Z")
    # Tight winners for the unrestricted lower bound, allowing U and V
    # different weights. The coefficients are for X, Y, u, v, z, Q.
    rows = [(1, 0, 0, 0, 0, -1), (0, 1, 0, 0, 0, -1),
            (0, 0, 1, 0, 1, -1), (Fraction(2, 5), Fraction(1, 7), 0, 1, 0, -1)]
    multipliers = (Fraction(3, 5), Fraction(6, 7), 1, 1)
    primal = (35, 35, 16, 16, 19, 35)
    check(all(dot(row, primal) == 0 for row in rows), "slack winner")
    certificate = tuple(dot(col, multipliers) for col in zip(*rows, strict=True))
    check(certificate == (1, 1, 1, 1, 1, -Fraction(121, 35)), "sum certificate")

    # Independent check over individual labelled subsets of the 15 voters.
    flat = [tuple(v for n, v in zip(sizes, w, strict=True) for _ in range(n))
            for w in (first, second)]
    winning = 0
    for x in product((0, 1), repeat=15):
        win = dot(x, flat[0]) >= q
        check(win == (dot(x, flat[1]) >= q), x)
        winning += win
    check(winning == 30168, "labelled count")
    print(f"  direct labelled comparison {winning}/{2**15} winning, certificate OK")


if __name__ == "__main__":
    for r in (1, 2, 3, 4):
        family(r)
    family(3, passer=True)
    family(3, initial=True)
    unique()
    print("PASS")
