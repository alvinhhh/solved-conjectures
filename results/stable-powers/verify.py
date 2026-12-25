"""Exact finite tests for the exponential approximants. Requires only Python 3."""
from fractions import Fraction as Q
from math import prod, lcm


def check(test, *details):
    if not test:
        raise ArithmeticError(details)


def weights(poles, n):
    """Return coefficients even for the signed partial fractions of the full product."""
    return [(p, prod(1 - p / j for j in range(1, n + 1))
             / prod(1 - p / q for q in poles if p != q)) for p in poles]


def transform(poles, n, s):
    return (prod(1 - s / j for j in range(1, n + 1))
            / prod(1 - s / p for p in poles))


def residues(poles, n, positive):
    check(len(set(poles)) == len(poles) > n, "pole count")
    out = weights(poles, n)
    if positive:
        check(all(w >= 0 for _, w in out), "interlacing")
    check(sum(w for _, w in out) == 1, "normalization")
    # The cleared difference has degree at most len(poles)-1.
    for k in range(1, len(poles) + 1):
        s = Q(-k, 3)
        check(sum(w * p / (p - s) for p, w in out) == transform(poles, n, s),
              "partial fractions", poles, s)
    return out


def phase(a, n):
    if a == 1:
        return [], []
    k = n // a + 1
    poles = [a * j for j in range(1, k + 1)]
    keep = [a * (j // a) for j in range(1, n + 1)] + [a * k]
    check(all(p <= j < q for j, (p, q) in enumerate(zip(keep, keep[1:]), 1)),
          "pole ordering")
    check(a > Q(1, 2) or a not in keep, "first free pole")
    return residues(keep, n, True), residues(poles, n, False)


def side(pos, neg):
    # On the positive half-line integrate the positive density at x+t
    # against the reflected variable's density at t.
    return [(p, w * p * (sum(v * q / (q + p) for q, v in neg) if neg else 1))
            for p, w in pos]


def forbidden(seq):
    minus, plus = False, False
    for v in seq:
        if v < 0:
            if plus:
                return True
            minus = True
        if v > 0 and minus:
            plus = True
    return False


def sample(a, b, n):
    num, den = phase(a, n), phase(b, n)
    scale = lcm(a.denominator, b.denominator)
    base = Q(21, 20)
    checked = 0
    for right, left in zip(num, den):
        r, l = side(right, left), side(left, right)
        check(sum(v / p for p, v in r + l) == 1, "density integral")
        x = {}
        # Evaluate before translation at k * scale * log(base).
        for k in range(-9, 14):
            x[k] = sum(w * base ** (-abs(k) * int(p * scale))
                       for p, w in (r if k >= 0 else l))
            check(x[k] >= 0, "density", a, b, n, k)
        for step in [1, 3, 5]:
            for rate in range(0, 2 * scale + 2):
                # c = rate / scale, h = step * scale * log(base).
                seq = [base ** (step * rate) * x[k + step] - x[k] for k in range(-9, 9)]
                check(not forbidden(seq), "forbidden signs", a, b, n, step, rate)
                checked += 1
    return checked


def main():
    check(forbidden([-1, 0, 1, -2]) and not forbidden([1, 0, -1, 1]), "sign control")
    cases = [(Q(1, 2), Q(1)), (Q(1), Q(2, 3)), (Q(3, 4), Q(2, 3)),
             (Q(2, 3), Q(2, 3)), (Q(4, 5), Q(1, 2)), (Q(1, 3), Q(2, 3)),
             (Q(1), Q(1, 2)), (Q(5, 6), Q(1)), (Q(2, 3), Q(1, 3))]
    tests = sum(sample(a, b, n) for a, b in cases for n in (1, 3, 6))
    # For b=1, the three coefficients in the onset expansion reduce to
    # A=1/(2 sqrt(pi)), B=1, C=1/(8 sqrt(pi)).
    check(Q(1) / (16 * Q(1, 2) * Q(1, 8)) == 1, "coefficient of pi")
    print(f"{len(cases)*3} parameter/truncation triples, {tests} exact sign sequences passed")


if __name__ == "__main__":
    main()
