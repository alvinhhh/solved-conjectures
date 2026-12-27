"""Exact integer checks of binomial mass comparisons on open rank intervals."""
from bisect import bisect_left
from fractions import Fraction as Q
from itertools import accumulate, product
from math import comb




def require(condition, message='exact check failed'):
    if not condition:
        raise AssertionError(message)


def weights(n, p):
    a, b = p.numerator, p.denominator - p.numerator
    w = b ** n
    masses = [w]
    for j in range(n):
        w, rem = divmod(w * (n - j) * a, (j + 1) * b)
        require(rem == 0)
        masses.append(w)
    require(sum(masses) == (a + b) ** n)
    return masses


def violations(m, p, n, q):
    """All failing pairs, using a single pass over strictly positive overlaps."""
    a, b = weights(m, p), weights(n, q)
    da, db = sum(a), sum(b)
    i = j = 0
    x, y = a[0] * db, b[0] * da
    bad = set()
    while True:
        if a[i] * db < b[j] * da:
            bad.add((i, j))
        if x == y == da * db:
            return bad
        step_i, step_j = x <= y, y <= x
        if step_i:
            i += 1
            x += a[i] * db
        if step_j:
            j += 1
            y += b[j] * da


def direct(m, p, n, q):
    """Independent all-pairs calculation on the small grid."""
    def intervals(t, r):
        left = Q(0)
        for i in range(t + 1):
            mass = comb(t, i) * r**i * (1 - r)**(t - i)
            yield i, left, left + mass
            left += mass
        require(left == 1)
    return {(i, j) for (i, l, u), (j, a, b) in product(intervals(m, p), intervals(n, q))
            if max(l, a) < min(u, b) and b - a > u - l}


def checked(m, p, n, q):
    bad = violations(m, p, n, q)
    require({(m-i, n-j) for i, j in bad} == violations(m, 1-p, n, 1-q))
    return bad


def grid():
    ps = [Q(1, 4), Q(1, 3), Q(1, 2), Q(2, 3), Q(3, 4)]
    total = passed = 0
    for m in range(1, 7):
        for n in range(m + 1, 15):
            for p, q in product(ps, repeat=2):
                bad = checked(m, p, n, q)
                require(bad == direct(m, p, n, q))
                total += 1
                passed += not bad
    print('Small grid:', total, 'cases,', passed, 'ordered. Direct and reflected checks agree.')


def endpoint():
    for m in [4, 8, 16, 32]:
        n = m + 1
        t = Q(m, n)
        p, q = 1 - t**n, 1 - t**m
        a, b = weights(m, p), weights(n, q)
        da, db = sum(a), sum(b)
        cuts = list(accumulate(w * da for w in b))
        require(a[0]*db == cuts[0])
        require(bisect_left(cuts, (a[0] + a[1])*db) == 2)
        require(min(checked(m, p, n, q)) == (1, 2))
        # Tiny perturbations on each side of a common cut.
        shift = Q(1, 10**30)
        require(min(checked(m, p + shift, n, q)) == (0, 0))
        require(min(checked(m, p - shift, n, q)) == (0, 1))
    print('Endpoint ties and perturbations: 12 cases agreed, including reflection.')


def competing_tails():
    # The larger uncorrected ratio and larger corrected bound are on opposite tails.
    # The numerical log estimates in the report are not used for comparison.
    for m, p, q, n, j, upper in [
        (64, Q(396767, 10**6), Q(1, 6), 1286, 920, 1301),
        (32, Q(15059, 40000), Q(1, 10), 944, 774, 962),
    ]:
        b = weights(n, 1-q)
        require(sum(b[:j]) < p**m * sum(b) < b[j])
        require(checked(m, p, n, q) == {(m, n-j)})
        require(not checked(m, p, n+1, q))
        require(not checked(m, p, upper, q))
        print(f'm={m}, p={p}, q={q}: only {(m, n-j)} fails at n={n}. '
              f'Ordered at {n+1} and {upper}.')


def pivot():
    # x = 1/3 in the limit. Force t = 1 + x +/- 1/10 by varying s.
    for m, n, p in [
        (24, 294, Q(271044236159, 500000000000)),
        (64, 784, Q(259945349881, 500000000000)),
        (96, 1175, Q(514081157809, 10**12)),
    ]:
        j = n // 3
        for dt in (Q(-1, 10), Q(1, 10)):
            x = (j - Q(4, 3) - dt) / n
            s = 2*x / (1+x)
            b = weights(n, s)
            if dt < 0:
                require(sum(b[:j]) < (1-p)**m * sum(b) < b[j])
                require(checked(m, p, n, s) == {(0, j)})
            else:
                require(sum(b[:j]) > b[j])
    print('Pivot expansion: 3 exact first-atom failures and 3 opposite signs agreed.')


if __name__ == '__main__':
    grid()
    endpoint()
    competing_tails()
    pivot()
