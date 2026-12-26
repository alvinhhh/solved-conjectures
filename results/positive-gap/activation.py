"""Exact finite checks for the rates and the simultaneous event bound."""
from fractions import Fraction as Q
from itertools import combinations_with_replacement
from math import lcm, prod


def require(ok, message):
    if not ok:
        raise ArithmeticError(message)


def rate_test(n, atoms):
    """Clear the rational exponents of the no-hit factors exactly."""
    size = len(atoms)
    counts = [sum(1 for a in atoms if a >> i & 1) for i in range(n)]
    if min(counts) == 0 or max(counts) == size:
        return 0
    scale = lcm(*counts)
    records = []
    for a in atoms:
        if a:
            c = min(counts[i] for i in range(n) if a >> i & 1)
            records.append((a, Q(size-c, size) ** (scale//c)))
    for i, c in enumerate(counts):
        absence = prod(b for a, b in records if a >> i & 1)
        require(absence >= Q(size-c, size)**scale, 'coordinate capacity')
    for subset in range(1 << len(records)):
        factors = [b for j, (_, b) in enumerate(records) if subset >> j & 1]
        x = Q(len(factors), size)
        require(prod(factors) <= (1 - x/n)**(n*scale), 'hit curve')
    return 1 << len(records)


def event_test():
    # Two overlapping edges of mass 3/8. Supplement their common coordinate.
    source = {0: Q(1, 4), 3: Q(3, 8), 6: Q(3, 8)}
    out = {}
    for mask in range(8):
        union, weight = 0, Q(1)
        for i, (label, rate) in enumerate(((3, Q(3, 8)), (6, Q(3, 8)), (2, Q(9, 25)))):
            if mask >> i & 1:
                union |= label
                weight *= rate
            else:
                weight *= 1-rate
        out[union] = out.get(union, 0) + weight
    require(sum(out.values()) == 1, 'normalization')
    for i in range(3):
        require(sum(v for a, v in out.items() if a >> i & 1) ==
                sum(v for a, v in source.items() if a >> i & 1), 'marginal')
    events = []
    for bits in range(256):
        fam = [a for a in range(8) if bits >> a & 1]
        if all((a | b) in fam for a in fam for b in range(8)):
            events.append(bits)
    require(len(events) == 20, 'upward-closed families')

    def prob(law, e):
        return sum((v for a, v in law.items() if e >> a & 1), Q(0))

    for e in events:
        require(prob(out, e) >= 1-(1-prob(source, e)/3)**3, 'domination')
        for h in events:
            require(prob(out, e & h) >= prob(out, e)*prob(out, h), 'association')
    print('20 events and 400 covariance inequalities passed.')


if __name__ == '__main__':
    checks = sum(rate_test(n, a) for n, k in ((2, 6), (3, 4), (3, 5), (4, 3))
                 for a in combinations_with_replacement(range(1 << n), k))
    require(checks > 0, 'no tests')
    print(f'{checks} exact subfamily bounds passed.')
    event_test()
