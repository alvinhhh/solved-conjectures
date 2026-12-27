"""Rational checks of the bounds in PROOF.md and direct conditional rank counts."""
from fractions import Fraction as F
from math import lcm




def require(condition, message='exact check failed'):
    if not condition:
        raise AssertionError(message)


def check_bounds():
    m0 = 2**21
    # The variance divided by m^2 lies between these bounds for m >= m0.
    require(2 * (1 - F(1, m0**2)) * F(3, 16) >= F(1, 4))
    require(3 + F(4, m0**2) <= 4)  # fourth moment / variance squared
    width = F(1, 128)  # m times strip width
    reversal = (1 - F(1, 4))**2 / 8 - F(1, 2*8**2) - 4*width
    require(reversal == F(1, 32))
    first = (width/2) * reversal
    second = width/128 + width**2  # uses m >= 128
    require(first == second == F(1, 8192))
    threshold = first/2
    require((first-threshold)**2 / second == F(1, 2**15))
    require(threshold - F(64, m0) == F(1, 2**15))


def conditional_probability(m, u, v):
    """At a fixed row (u,v), convolve the actual rank-difference increments."""
    require(0 < u < v < 1)
    # Integral of 2(x-y) + 2*1{x<y} over [0,u] x [0,v].
    both = u*v*(u-v) + 2*u*v - u*u
    plus, minus = u-both, v-both
    probabilities = [minus, 1-plus-minus, plus]
    require(min(probabilities) >= 0)
    base = lcm(*(p.denominator for p in probabilities))
    weights = [int(base*p) for p in probabilities]
    counts = [1]
    n = m*m
    for _ in range(n-1):
        updated = [0]*(len(counts)+2)
        for j, weight in enumerate(weights):
            for i, count in enumerate(counts):
                updated[i+j] += weight*count
        counts = updated
    require(sum(counts) == base**(n-1))
    # Index n-1 denotes zero. Include differences 1 through 8m.
    return F(sum(counts[n:n+8*m]), sum(counts))


if __name__ == "__main__":
    check_bounds()
    # Smaller illustrative samples, using only the conditional estimate (2).
    cases = [conditional_probability(m, u, u+F(1, divisor*m))
             for m in (9, 12)
             for u in (F(1, 4), F(1, 2), F(3, 4))
             for divisor in (128, 256)]
    require(min(cases) >= F(1, 32))
    print(f"Exact constants and {len(cases)} conditional rank laws passed.")
