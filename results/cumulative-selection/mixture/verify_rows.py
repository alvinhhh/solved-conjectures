"""Additional exact checks of the 11/5 certificate.

Uses check.py for the proposed V and cap sequences. Reconstructs the score
from windows, computes charges from their defining inequalities, checks the
budgets by direct sums and evaluates comparison mass by harmonic prefix sums.
"""
from fractions import Fraction
from math import lcm

import check

# Read the integer coefficients from the actual selection algorithm.
from selection import TWELVE

P = [200] + [200 + length for length, weight in TWELVE]
if not ([Fraction(p, 200) for p in P] == check.p):
    raise AssertionError('verify_rows.py failed at check 16')
normalizer = sum(length * weight for length, weight in TWELVE)
weights = [Fraction(200 * weight, normalizer) for length, weight in TWELVE]
if not (weights == check.weight):
    raise AssertionError('verify_rows.py failed at check 19')
R = lcm(*(v.denominator for v in weights))
windows = [(p - 200, int(w * R)) for p, w in zip(P[1:], weights)]
if not (sum(length * w for length, w in windows) == 200 * R):
    raise AssertionError('verify_rows.py failed at check 22')


def numerator(z, t):
    """200 R t times the score for cutoff z/200 at t."""
    return sum(w * min(t * length, max(0, z - 200 * t))
               for length, w in windows)


def charges(K, m, G):
    """Find the smallest nonnegative 5 G D_a by the knot comparisons."""
    fees = [(0, 1)] * (K + 1)
    for a in range(1, K):
        top, bottom = 0, 1
        for p in P[1:-1]:
            # q = numerator(p, 1)/(200 R)
            q = numerator(p, 1)
            deficit = 11 * ((m[a] - a * G) * q - (p - 200) * a * G * R)
            if deficit <= 0:
                continue
            if not (a >= 2):
                raise AssertionError('verify_rows.py failed at check 42')
            delta = numerator(p * a, a - 1) - (a - 1) * q
            if not (delta > 0):
                raise AssertionError('verify_rows.py failed at check 44')
            if deficit * (a - 1) * bottom > delta * top:
                top, bottom = deficit * (a - 1), delta
        fees[a] = top, bottom
    return fees


def prefix_tests(K, m, V, G, fees):
    """Verify (3)–(5) for a supplied weight vector without envelope bounds."""
    k = K - 1
    if not (V[0] == 0 and V[1] >= 3 * G and V == sorted(V)):
        raise AssertionError('verify_rows.py failed at check 54')
    if not (all(t * G <= m[t] <= K * G and 200 * m[t] <= P[-1] * t * G
               for t in range(1, K))):
        raise AssertionError('verify_rows.py failed at check 55')
    H = lcm(*range(1, K))
    harmonic = [0]
    for t in range(1, K):
        harmonic.append(harmonic[-1] + (V[t] - V[t - 1]) * (H // t))

    def comparisons(z, end):
        # For z/200, each window is saturated through floor(z/p).
        end = min(end, z // 200)
        result = 0
        for length, w in windows:
            stop = min(end, z // (length + 200))
            tail = z * (harmonic[end] - harmonic[stop]) - 200 * H * (V[end] - V[stop])
            result += w * (length * H * V[stop] + tail)
        return result

    for x in range(3, K + 1):
        if not (comparisons(200 * x, k) >= 200 * H * G * R * x):
            raise AssertionError((K, x))
    for a in range(2, K):
        for p in P[1:-1]:
            q = numerator(p, 1)
            if not (comparisons(p * a, a) >= H * (q * V[a] + (200 * R - q) * G * a)):
                raise AssertionError('verify_rows.py failed at check 77')
    for T in range(1, K):
        cost = sum(max(V[T] - G * i, 0) for i in range(1, K))
        cost += sum(max(m[a] - V[T], 0) for a in range(1, T + 1))
        budget = 11 * sum(m[a] - a * G for a in range(1, T + 1))
        top, bottom = fees[T + 1]
        if not ((budget - 5 * cost) * bottom >= top):
            raise AssertionError((K, T))


def row_tests(K, m, V, G, fees):
    """Directly verify (6) on every position pair and integer unit cutoff."""
    k = K - 1
    H = lcm(*range(1, K))
    un = 200 * R * H
    count = 0
    # Position K represents all positions past k. Beyond the final cutoff
    # every score and both rewards have stabilized.
    for x in range(1, (P[-1] * k + 199) // 200 + 2):
        X = min(x, K)
        U = [0] + [numerator(200 * x, t) * (H // t) for t in range(1, K)]
        for i in range(1, K + 1):
            comparison = 0
            for a in range(1, K + 1):
                margin = un * G * (11 * max(0, X - a) - 5 * max(0, X - i))
                if a <= k:
                    if i <= k:
                        W = max(0, V[a] - G * i) - max(0, V[a - 1] - G * i)
                        comparison += 5 * W * U[a]
                    coeff = 11 * (m[a] - a * G) - 5 * max(0, m[a] - max(i * G, V[a]))
                    margin -= coeff * U[a]
                    if a > 1:
                        top, bottom = fees[a]
                        margin += top * (U[a - 1] - U[a]) // bottom
                if not (margin + comparison >= 0):
                    raise AssertionError((K, x, i, a))
                count += 1
    return count


def main():
    caps = check.makecaps(90) + [a * 3275000 for a in range(91, 405)]
    factors = [None, None] + [check.terms(a) for a in range(2, 300)]
    cases = list(range(3, 21)) + [26, 41, 60, 61, 89, 90, 127, 199, 298, 299, 300, 301, 401]
    counts = 0
    for K in cases:
        if K < 300:
            G = 10**6
            V, _ = check.finite_weights(K, caps, factors)
        else:
            proposed = [0] + [max(3, K * check.f(Fraction(2 * t + 1, 2 * K)) + Fraction(1, 25))
                              for t in range(1, K)]
            G = lcm(10**6, *(v.denominator for v in proposed))
            V = [int(v * G) for v in proposed]
        m = [min(K * G, v * (G // 10**6)) for v in caps[:K]]
        fees = charges(K, m, G)
        prefix_tests(K, m, V, G, fees)
        if K <= 20:
            counts += row_tests(K, m, V, G, fees)
    print("Passed direct prefix tests at", len(cases), "values of K")
    print("Passed", counts, "unit-row inequalities across all position pairs for K = 3,...,20")


if __name__ == "__main__":
    main()
