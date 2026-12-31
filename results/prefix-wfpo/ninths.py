"""Check the rational comparisons for the eight-ninths proof.

Uses the first four positive terms of the logarithm series. No floating
point evaluation of logarithms or numerical optimization is required.
"""
from fractions import Fraction as Q


def require(condition, label):
    if not condition:
        raise ValueError(label)


def bound(target, delta, price, credit):
    require(0 < target < 1 and 0 < delta < 1, "target or weight")
    require(0 < credit < price < 1, "step parameters")
    low = target * delta
    high = low + delta
    ratio = (price - credit) / price
    require(ratio**2 <= low / high, "square comparison")
    require(ratio <= 1 - credit, "slope comparison")
    # The common penalty vanishes beyond t = 1 / (1 - price).
    c = 1 - price
    z = (1 - c) / (1 + c)
    require(0 < z < 1, "logarithm domain")
    log_lower = 2 * sum(z**n / n for n in range(1, 8, 2))
    require(log_lower > Q(49, 50), "finite logarithm bound")
    # Integrate (1/t - c)^2 from 1 to 1/c and add price^2.
    penalty = price**2 + (1 - c) + c**2 * (1/c - 1) - 2*c*Q(49, 50)
    require(penalty == Q(103, 200), "integrated expression")
    floor = price - credit**2/2 - penalty/(4*high)
    needed = 1 - target * (1 - delta)
    require(floor > needed, "insufficient margin")
    return log_lower, floor, needed, floor - needed


def main():
    data = (Q(8, 9), Q(5, 18), Q(5, 8), Q(1, 5))
    log_lower, floor, needed, margin = bound(*data)
    require(needed == Q(29, 81), "target mismatch")
    print("log lower bound", log_lower)
    print("certified floor", floor, "required", needed, "margin", margin)
    failures = [(Q(7, 8), *data[1:]), (*data[:3], Q(1, 6)),
                (data[0], Q(0), *data[2:]), (*data[:2], Q(1), data[-1])]
    for bad in failures:
        try:
            bound(*bad)
        except ValueError:
            continue
        raise RuntimeError(f"accepted negative control {bad}")
    print("PASS, rejected", len(failures), "negative controls")


if __name__ == "__main__":
    main()
