"""Exact finite illustrations of the rank theorem; these checks are not a proof.

Run with ``python3 -IB verify.py`` (also works with ``-IBO``).
Only Fraction arithmetic is used for probabilities and coefficient identities.
"""

from fractions import Fraction
from math import comb


def require(condition, message):
    """Keep every check active when Python optimization is enabled."""
    if not condition:
        raise RuntimeError(message)


def rank_by_arrivals(x, opponents):
    """Follow the Plackett–Luce choices until the distinguished arrival."""
    m = len(opponents)
    reach = [Fraction(0)] * (1 << m)
    reach[0] = Fraction(1)
    ranks = [Fraction(0)] * (m + 1)
    for mask, probability in enumerate(reach):
        remaining = [i for i in range(m) if not (mask >> i) & 1]
        total = x + sum((opponents[i] for i in remaining), Fraction(0))
        ranks[mask.bit_count()] += probability * x / total
        for i in remaining:
            reach[mask | (1 << i)] += probability * opponents[i] / total
    return ranks


def survivor_integrals(x, opponents):
    """Integrate the expansion sum_J (z-1)^|J| exp(-t sum_J a)."""
    m = len(opponents)
    coefficients = [Fraction(0)] * (m + 1)
    for mask in range(1 << m):
        size = mask.bit_count()
        rate = x + sum(
            (a for i, a in enumerate(opponents) if (mask >> i) & 1),
            Fraction(0),
        )
        for k in range(size + 1):
            coefficients[k] += Fraction((-1) ** (size - k) * comb(size, k), rate)
    return coefficients


def differences(coefficients, order):
    """Coefficients after multiplying the polynomial by (1-z)^order."""
    result = list(coefficients)
    for _ in range(order):
        result = [result[0]] + [
            result[k] - result[k - 1] for k in range(1, len(result))
        ] + [-result[-1]]
    return result


def check_distribution(x, opponents):
    x, opponents = Fraction(x), tuple(map(Fraction, opponents))
    require(x > 0 and all(a > 0 for a in opponents), "nonpositive rate")
    ranks = rank_by_arrivals(x, opponents)
    integrated = [x * q for q in reversed(survivor_integrals(x, opponents))]
    context = f"x={x}, opponents={opponents}"
    require(ranks == integrated, f"independent calculations disagree: {context}")
    require(all(p > 0 for p in ranks), f"nonpositive probability: {context}")
    require(sum(ranks) == 1, f"probabilities do not sum to one: {context}")
    declining = False
    for left, right in zip(ranks, ranks[1:]):
        require(not (declining and right > left), f"not unimodal: {context}")
        declining |= right < left
    modes = [i for i, p in enumerate(ranks) if p == max(ranks)]
    equal_rates = all(a == x for a in opponents)
    if equal_rates:
        require(ranks == [Fraction(1, len(ranks))] * len(ranks), "not uniform")
    else:
        require(len(modes) <= 2, f"too many modes: {context}")
        require(modes[-1] - modes[0] == len(modes) - 1, "separated modes")
    return ranks


def main():
    distributions = 0
    for n in range(1, 10):
        check_distribution(Fraction(3, 2), [Fraction(3, 2)] * (n - 1))
        distributions += 1
    for n in range(5, 10):
        for x in (Fraction(1, 7), Fraction(7, 3), Fraction(31, 2)):
            # Labelled opponents include repetitions and unequal rational rates.
            opponents = [Fraction((i * i) % 7 + 1, 2) for i in range(1, n)]
            check_distribution(x, opponents)
            distributions += 1
    check_distribution(2, [5])
    distributions += 1
    tied = check_distribution(7, [3, 8])
    require(tied == [Fraction(7, 18), Fraction(7, 18), Fraction(2, 9)],
            "nonuniform two-mode example failed")
    distributions += 1

    deletion_checks = 0
    opponents = (Fraction(1, 2), Fraction(2), Fraction(2), Fraction(5, 3), Fraction(7))
    x = Fraction(4, 3)
    full = survivor_integrals(x, opponents)
    for i, rate in enumerate(opponents):
        deleted = opponents[:i] + opponents[i + 1:]
        base = survivor_integrals(x, deleted)
        shifted = survivor_integrals(x + rate, deleted)
        for h in range(4):
            left = differences(full, h)
            first, second = differences(base, h), differences(shifted, h + 1)
            for k, value in enumerate(left):
                rhs = (first[k] if k < len(first) else 0) - second[k]
                require(value == rhs, f"deletion identity failed: i={i}, h={h}, k={k}")
                deletion_checks += 1

    constant_checks = 0
    a = Fraction(3, 2)
    for m in range(1, 7):
        for x in (Fraction(1, 3), a, Fraction(11, 2)):
            integrals = survivor_integrals(x, [a] * m)
            for h in range(4):
                coefficients = differences(integrals, h)
                product = integrals[0]
                for k in range(m + 1):
                    if k:
                        product *= (x / a - h + k - 1) / k
                    require(coefficients[k] == product,
                            f"equal-rate formula failed: m={m}, x={x}, h={h}, k={k}")
                    constant_checks += 1

    print(f"OK: {distributions} rank distributions; 9 uniform; 1 nonuniform mode tie")
    print(f"OK: {deletion_checks} deletion identities; {constant_checks} equal-rate coefficients")


if __name__ == "__main__":
    main()
