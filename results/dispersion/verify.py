"""Exact checks for the finite examples, rank adjustment, and distribution tests."""

from bisect import bisect_left
from fractions import Fraction as Q
from itertools import accumulate, combinations, product
from math import comb, gcd


def require(condition):
    if not condition:
        raise AssertionError("exact check failed")


def law(weights, gaps):
    require(len(weights) == len(gaps) + 1 >= 2)
    require(min(weights) > 0 and min(gaps) > 0)
    levels = tuple(Q(sum(weights[:i]), sum(weights)) for i in range(len(weights) + 1))
    return levels, tuple(gaps)


def uniform(*gaps):
    return law((1,) * (len(gaps) + 1), gaps)


def cuts(f):
    levels, gaps = f
    return tuple(zip(levels[1:-1], gaps))


def cells(f):
    levels, _ = f
    return tuple(zip(levels, levels[1:]))


def overlap(i, j):
    return max(i[0], j[0]) < min(i[1], j[1])


def masses(f, g, strict=False):
    return all((d - c < b - a if strict else d - c <= b - a)
               for a, b in cells(f) for c, d in cells(g)
               if overlap((a, b), (c, d)))


def discrete(f, g, join=False):
    # Definition 3.4, using the two overlaps directly.
    if not masses(f, g):
        return False
    x, y = cells(f), cells(g)
    for i, p in enumerate(f[1]):
        for j, q in enumerate(g[1]):
            left = overlap(x[i], y[j])
            right = overlap(x[i + 1], y[j + 1])
            relevant = (left or right) if join else (left and right)
            if relevant and p > q:
                return False
    return True


def classical(f, g):
    h = dict(cuts(g))
    return all(p <= h.get(r, 0) for r, p in cuts(f))


def sums(f, g):
    return [(sum(d for z, d in cuts(g) if l < z <= r),
             sum(d for z, d in cuts(g) if r <= z < h))
            for (l, r), (_, h) in zip(cells(f), cells(f)[1:])]


def cumulative(f, g, strict=False):
    return masses(f, g, strict) and all(
        (p < min(pair) if strict else p <= min(pair))
        for p, pair in zip(f[1], sums(f, g)))


def rho(f, g):
    return max((h - l for l, h in cells(g)
                if any(l < r < h for r, _ in cuts(f))), default=Q(0))


def padded(f, g, budget, symmetric=False):
    """Decide (3) exactly for every real split a+b=budget and all u,v.

    For any nonempty consecutive block of F cuts r,...,s, the smallest
    possible G sum comes from u=r and v just above s. This picks exactly
    the G cuts in [r-a,s+b]. Inclusion and admissibility change only at
    finitely many split values, including the endpoint equalities.
    """
    cf, cg = cuts(f), cuts(g)
    for i, (r, _) in enumerate(cf):
        required = 0
        for s, d in cf[i:]:
            required += d
            knots = {Q(0), budget}
            for z in g[0]:
                for a in (r - z, s + budget - z):
                    if 0 <= a <= budget:
                        knots.add(a)
            seq = sorted(knots)
            knots.update((l + h) / 2 for l, h in zip(seq, seq[1:]))
            for a in ([budget / 2] if symmetric else knots):
                low, high = r - a, s + budget - a
                if 0 < low and high < 1:
                    if sum(e for z, e in cg if low <= z <= high) < required:
                        return False
    return True


def examples():
    f, g = uniform(2), uniform(2, 2)
    h = law((2, 1, 1, 2), (2, 1, 2))
    require(discrete(f, g) and discrete(f, g, join=True))
    require(classical(g, h) and not classical(f, h))
    require(dict(cuts(f)).keys() < dict(cuts(h)).keys())
    require(not classical(f, g))
    require(rho(f, g) == Q(1, 3))
    asymmetric = law((49, 50, 1), (2, 2))
    require(discrete(f, asymmetric) and rho(f, asymmetric) == Q(1, 2))
    require(padded(f, asymmetric, Q(2, 100), symmetric=True))
    require(not padded(f, asymmetric, Q(1, 100), symmetric=True))
    require(not padded(f, asymmetric, Q(2, 100)))

    for m in (3, 7, 10**6):
        f, g = uniform(m, m), uniform(m + 1, m + 1, m + 1)
        h = uniform(m + 2, m + 2, 1, 1, m + 2, m + 2)
        require(sums(f, g) == [(m + 1, m + 1)] * 2)
        require(sums(g, h) == [(m + 2, m + 3), (m + 3, m + 3), (m + 3, m + 2)])
        require(sums(f, h) == [(2*m + 4, 2), (2, 2*m + 4)])
        require(cumulative(f, g, strict=True) and cumulative(g, h, strict=True))
        require(not cumulative(f, h))
        require(discrete(f, g) and not discrete(g, h))
        a, b = uniform(m), uniform(m, 1, m)
        require(cumulative(a, b, strict=True) and not classical(a, b))
        require(dict(cuts(a)).keys() < dict(cuts(b)).keys())
    print("Finite obstruction, strict 3/4/7 chain, nested non-equivalence: passed")


def minimal_uniform_chain():
    # For a<b<c<=6, certify each outer block by disjoint whole inner blocks.
    def blocks(levels, i, cuts):
        left, mid, right = levels[i-1:i+2]
        return ({x for x in cuts if left < x <= mid},
                {x for x in cuts if mid <= x < right})

    checked = 0
    for a, b, c in combinations(range(2, 7), 3):
        f, g, h = [tuple(Q(k, n) for k in range(n+1)) for n in (a, b, c)]
        for i in range(1, a):
            for required, available in zip(blocks(f, i, g[1:-1]), blocks(f, i, h[1:-1])):
                choices = [blocks(g, g.index(x), h[1:-1]) for x in required]
                require(any(set().union(*picked) <= available
                           and len(set().union(*picked)) == sum(map(len, picked))
                           for picked in product(*choices)))
                checked += 1
    print(f"Uniform chains through six atoms: {checked} block certificates passed")


def literal_indices():
    # Interpret the printed p_i, q_i as individual masses, with p_0 = 0.
    f, g, h = (15, 20, 65), (10, 12, 16, 27, 35), (8, 5, 11, 14, 22, 5, 28, 7)

    def holds(x, y, dx, dy):
        require(sum(x) == sum(y) == 100)
        left, right = law(x, (dx,)*(len(x)-1)), law(y, (dy,)*(len(y)-1))
        require(masses(left, right, strict=True))
        return all(dx <= dy * min(sum(l < z <= r for z in y[:-1]),
                                  sum(r <= z < t for z in y[:-1]))
                   for l, r, t in zip((0,)+x, x, x[1:]))

    require(holds(f, g, 1, 2) and holds(g, h, 2, 3) and not holds(f, h, 1, 3))
    print("Individual-mass reading with zero initial endpoint: passed")


def split_check(f, g):
    """Compare the local criterion with direct summation over every block.

    With all cuts in fifths, testing multiples of one tenth includes every
    breakpoint and every open interval between successive breakpoints.
    """
    cf, cg = cuts(f), cuts(g)
    for x, y in product(range(11), repeat=2):
        a, b = Q(x, 10), Q(y, 10)
        local = all(r-l <= a or h-r <= b for r, _ in cf
                    for l, h in cells(g) if l < r < h)
        direct = True
        for i, (r, _) in enumerate(cf):
            req = 0
            for z, d in cf[i:]:
                req += d
                if r-a > 0 and z+b < 1:
                    direct &= req <= sum(e for t, e in cg if r-a <= t <= z+b)
        require(local == direct)


def grid():
    # All nontrivial laws with cuts in fifths and positive gaps 1 or 2.
    laws = []
    for mask in product(range(3), repeat=4):
        if any(mask):
            levels = (0,) + tuple(i for i, d in enumerate(mask, 1) if d) + (5,)
            weights = tuple(b-a for a, b in zip(levels, levels[1:]))
            laws.append(law(weights, tuple(d for d in mask if d)))
    n = pos = 0
    for f, g in product(laws, repeat=2):
        if discrete(f, g):
            n += 1
            split_check(f, g)
            d = rho(f, g)
            require(cumulative(f, g))
            require(padded(f, g, d))
            require((d == 0) == classical(f, g))
            if d:
                pos += 1
                require(not padded(f, g, d - Q(1, 100)))
                delta = max(min(abs(r-s) for s, _ in cuts(g)) for r, _ in cuts(f))
                require(delta <= d / 2)
                require(padded(f, g, 2*delta, symmetric=True))
                require(not padded(f, g, 2*delta - Q(1, 100), symmetric=True))
    print(f"{len(laws)} laws, {len(laws)**2} ordered pairs, {n} wedge comparisons, "
          f"{pos} positive sharp budgets, {121*n} split tests: passed")


def geometric_grid():
    # Write k/100 as a positive integral power of a primitive rational.
    # The exponent vectors are proportional exactly for rational log ratios.
    def primitive(k):
        def exponent(a, p):
            e = 0
            while a % p == 0:
                e += 1
                a //= p
            return e

        vec = [exponent(k, p) - exponent(100, p) for p in range(2, 100)
               if all(p % j for j in range(2, p))]
        power = gcd(*vec)
        return tuple(e // power for e in vec), power

    p, q = Q(97, 100), Q(81, 100)
    i = ((1-p)**2, 1-p)
    j = ((1-q)**3, (1-q)**2)
    require(max(i[0], j[0]) < min(i[1], j[1]))
    require(j[1]-j[0] > i[1]-i[0])
    roots = {p: primitive(100 - p) for p in range(1, 100)}
    exceptions, rational = [], []
    ordinary = 0
    for p in range(1, 100):
        for q in range(1, p):
            covered = 100*q <= p*(100-q)
            ordinary += covered
            (base_p, a), (base_q, b) = roots[p], roots[q]
            if base_p == base_q:
                rational.append((p, q))
                # Exact check on one period, clearing all fractional powers.
                passed = all(q**b * 100**((a*i) % b) <= p**b * (100-q)**((a*i) % b)
                             for i in range(b))
                if passed and not covered:
                    exceptions.append((p, q))
    require(ordinary == 2994 and len(rational) == 9)
    require(exceptions == [(100 - k*k, 100 - 10*k) for k in range(6, 0, -1)])
    print(f"Geometric grid: {ordinary} covered, extra pairs in hundredths {exceptions}")


def binomial_grid():
    # Compare the exact finite test to a sweep of every open overlap.
    counts = [tuple(comb(n, i) for i in range(n+1)) for n in range(261)]
    ends = [tuple(accumulate(row)) for row in counts]

    def full(m, n):
        shift = n - m
        i = j = 0
        while i <= m and j <= n:
            if counts[m][i] << shift < counts[n][j]:
                return False
            a, b = ends[m][i] << shift, ends[n][j]
            i += a <= b
            j += b <= a
        return True

    require(full(2, 4))
    tests = yes = 0
    for m in range(1, 21):
        for n in range(m + 1, 13*m + 1):
            reduced = all(counts[n][bisect_left(ends[n], ends[m][k] << (n - m))]
                          <= counts[m][k] << (n - m) for k in range((m + 1)//2))
            require(reduced == full(m, n))
            tests += 1
            yes += reduced
    print(f"Binomial grid: {tests} pairs, {yes} ordered, no mismatch with (4)")


if __name__ == "__main__":
    examples()
    minimal_uniform_chain()
    literal_indices()
    grid()
    geometric_grid()
    binomial_grid()
