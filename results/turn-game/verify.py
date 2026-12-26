"""Run with python3 check.py. Exact probabilities, no dependencies."""
from fractions import Fraction as F
from itertools import product
from math import prod




def require(condition, message='exact check failed'):
    if not condition:
        raise AssertionError(message)


def words(n):
    return product((0, 1), repeat=n)


def tree(law):
    """Return the conditional win probability for the player retaining the turn after each prefix."""
    require(sum(law.values()) == 1 and min(law.values()) > 0)
    keep = {}

    # At a success choose between retaining and exchanging roles.
    # The terminal payoff is taken directly from the final bit.
    def solve(h):
        if h in law:
            return law[h], law[h] * h[-1]
        m0, w0 = solve(h + (0,))
        m1, w1 = solve(h + (1,))
        w = w0 + w1
        keep[h] = w / (m0 + m1)
        if h and h[-1]:
            w = max(w, m0 + m1 - w)
        return m0 + m1, w

    solve(())
    return keep


def markov(n, a, b):
    pi = a / (1 - b + a)
    law = {}
    for x in words(n):
        ps = [pi] + [b if i else a for i in x[:-1]]
        law[x] = prod(p if i else 1-p for i, p in zip(x, ps))
    return law


for a, b, expected in [(F(9,20), F(2,5), (40, 43, 51)),
                       (F(1,10), F(3,5), (60, 40, 40))]:
    law = markov(3, a, b)
    mass = sum(v for x, v in law.items() if x[0])
    p, q = (sum(v for x, v in law.items() if x[0] and x[i])/mass for i in (1, 2))
    k = tree(law)[1,]
    require((100*p, 100*q, 100*k) == expected)
    require((max(p, q) < F(1,2)) == (k > F(1,2)))
    print('conditional probabilities', p, q, 'keep', k, 'pass', 1-k)

for n in range(3, 10):
    base = {x: F(2**x.count(0), 3**n) for x in words(n)}
    for s in (-1, 1):
        law = {x: v + s * (-1)**sum(x) * F(1, 2*6**(n-1)) for x, v in base.items()}
        for j in range(n):
            for y in words(n-1):
                pair = [y[:j]+(i,)+y[j:] for i in (0, 1)]
                require(sum(law[x] - base[x] for x in pair) == 0)
        ks = tree(law)
        require(all(v < F(1,2) for h,v in ks.items() if len(h) >= 2 and h[-1]))
        require(1-2*ks[1,] == (1-s*F(3,2)) / 3**(n-1))
print('Matched proper marginals and opposite strict actions for n=3,...,9')


def sign(x):
    return (x > 0) - (x < 0)


def predicted(a, b, n):
    """Signs of the pass advantage from the one-switch theorem."""
    if b == F(1,2):
        return [0] + [sign(b-a)]*(n-1)
    if b > F(1,2):
        if a + b >= 1:
            return [-1]*n
        pi = a/(1-b+a)
        return [sign(1-2*(pi+(1-pi)*(b-a)**m)) for m in range(1, n+1)]
    t, d = 1-a-b, a-b
    if d <= 0 or (t >= 0 and t*t >= 4*d):
        return [1]*n
    z, w = 1, 1-2*b
    result = []
    for _ in range(n):
        result.append(sign(w))
        if w <= 0:
            return result + [-1]*(n-len(result))
        z, w = w, t*w-d*z
    return result


for i, j in product(range(1, 20), repeat=2):
    a, b = F(i,20), F(j,20)
    # Direct optimal win probabilities conditional on previous bit zero or one.
    x, y = a, b
    for prediction in predicted(a, b, 40):
        require(sign(1-2*y) == prediction, (a, b, x, y))
        best = max(y, 1-y)
        x, y = (1-a)*x + a*best, (1-b)*x + b*best
print('One-switch classification agrees on 361 chains through 40 remaining trials')
