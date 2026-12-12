"""Construct the labelled dice and check every pair of face values exactly."""
import argparse
from math import isqrt


def eligible(p):
    return p > 3 and p % 4 == 3 and all(p % d for d in range(2, isqrt(p) + 1))


def build(p):
    if not eligible(p):
        raise ValueError("Expected a prime greater than three congruent to 3 modulo 4")
    m = (p - 1) // 2
    squares = {x * x % p for x in range(1, p)}
    chi = [0] + [1 if x in squares else -1 for x in range(1, p)]
    partial = [0]
    for x in range(1, m + 1):
        partial.append(partial[-1] + chi[x])
    h, rem = divmod(-sum(x * chi[x] for x in range(1, p)), p)
    if rem or h % 2 == 0 or len(squares) != m:
        raise ArithmeticError("Inconsistent character sums")
    sign = 1 if h > 0 else -1
    t = next(t for t in range(m + 1)
             if partial[t] == h and sign * partial[m - t] < abs(h))
    dice = [[] for _ in range(p)]
    for s, r in enumerate(sorted(squares)):
        order = sorted(range(1, p), key=lambda i: (t - r * sign * i) % p)
        order.insert(m, 0)
        for rank, die in enumerate(order, start=1):
            dice[die].append(s * p + rank)
    return dice, t, abs(h), sign * (h - partial[m - t])


def check(p, show=False):
    dice, t, ordinary, special = build(p)
    m = (p - 1) // 2
    if len(dice) != p or any(len(die) != m for die in dice):
        raise ArithmeticError("Wrong number of dice or faces")
    if sorted(v for die in dice for v in die) != list(range(1, p * m + 1)):
        raise ArithmeticError("Labels do not form the required interval")
    for i, first in enumerate(dice):
        for j, second in enumerate(dice):
            if i == j:
                continue
            wins = sum(x > y for x in first for y in second)
            margin = 2 * wins - m * m
            is_square = pow(j - i, m, p) == 1
            size = ordinary if i and j else special
            if size <= 0 or margin != (size if is_square else -size):
                raise ArithmeticError((p, i, j, wins, margin, is_square))
    if show:
        print(f"p={p}, cut={t}, margin sizes {ordinary} and {special}")
        for i, die in enumerate(dice):
            print(i, *die)
    return p * (p - 1) * m * m


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("prime", nargs="?", type=int, help="print and check one example")
    args = parser.parse_args()
    if args.prime is not None and not eligible(args.prime):
        parser.error("choose a prime greater than three congruent to 3 modulo 4")
    primes = [args.prime] if args.prime is not None else [p for p in range(4, 84) if eligible(p)]
    count = sum(check(p, show=args.prime is not None) for p in primes)
    print(f"Checked {len(primes)} primes and {count:,} ordered roll outcomes.")


if __name__ == "__main__":
    main()
