"""Small exact examples for the positive-correlation inequalities."""
from fractions import Fraction as F
from itertools import combinations, product
from math import prod




def require(condition, message='exact check failed'):
    if not condition:
        raise AssertionError(message)


def check_examples():
    even = [(0, 0, 0), (1, 1, 0), (1, 0, 1), (0, 1, 1)]
    odd = [tuple(1-i for i in x) for x in even]
    independent = list(product((0, 1), repeat=3))

    def mean(law, f):
        return F(sum(f(x) for x in law), len(law))

    for law in (even, odd, independent):
        for i, j in combinations(range(3), 2):
            require(mean(law, lambda x: x[i]) == mean(law, lambda x: x[j]) == F(1, 2))
            require(mean(law, lambda x: x[i]*x[j]) == F(1, 4))
    require([mean(law, all) for law in (even, odd, independent)] == [0, F(1, 4), F(1, 8)])
    require(mean(even, lambda x: min(2, sum(x))) == F(3, 2))
    require(mean(independent, lambda x: min(2, sum(x))) == F(11, 8))
    require(mean(odd, lambda x: x[0] and any(x[1:])) < F(1, 2)*mean(odd, lambda x: any(x[1:])))
    require(F(27, 19) > F(4, 3))


def check_equality():
    # Two half marginals, two quarter marginals, and two irrelevant large marginals.
    p = [F(1, 2), F(1, 2), F(1, 4), F(1, 4), F(3, 5), F(4, 5)]
    def f(x):
        a, b, i, j, *_ = x
        return 2*max(a, b) + max(a, i, j)

    def g(x):
        a, b, i, j, *_ = x
        return 2*(b+(1-b)*a) + a + (1-a)*(i+j)

    for x in product((0, 1), repeat=len(p)):
        require(f(x) <= g(x))
    law = {}
    for x, mass in [((1, 0, 0, 0), F(1, 2)), ((0, 1, 1, 0), F(1, 4)), ((0, 1, 0, 1), F(1, 4))]:
        for y, prob in [((1, 1), F(3, 5)), ((0, 1), F(1, 5)), ((0, 0), F(1, 5))]:
            law[x+y] = mass*prob
    require(all(f(x) == g(x) == 3 for x in law))
    out = {}
    c = F(3, 4)
    for x, mass in law.items():
        # Condition on the original atom and integrate the minimum thresholds.
        z = [t if t >= c else c if i else t/(4*(1-t)) for i, t in zip(x, p)]
        cuts = sorted({0, 1, *z})
        for lo, hi in zip(cuts, cuts[1:]):
            y = tuple(int(t >= hi) for t in z)
            out[y] = out.get(y, 0) + mass*(hi-lo)
    require(all(f(y) == g(y) for y in out))
    require(sum(m*f(y) for y, m in out.items()) == F(9, 4))
    def joint(dist, A):
        return sum(m for x, m in dist.items() if all(x[i] for i in A))
    sets = [A for k in range(len(p)+1) for A in combinations(range(len(p)), k)]
    for A in sets:
        value = joint(out, A)
        base = prod(p[i] for i in A)
        require(value >= base)
        if len(A) < 2:
            require(joint(law, A) == value == base)
        if len(A) == 2:
            require((value == base) == (max(p[i] for i in A) == F(1, 2) and not joint(law, A)))
        if len(A) >= 3:
            require(value > base)
        for B in sets:
            require(joint(out, A+B) >= value*joint(out, B))


if __name__ == '__main__':
    check_examples()
    check_equality()
    print('Passed parity, rank, association and six-coordinate equality checks.')
