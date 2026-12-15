"""Exact arithmetic checks for the interval and cut identities in the proof."""
from fractions import Fraction as F
from itertools import combinations, product


def check(value, label):
    if not value:
        raise ArithmeticError(label)


def integrate(a, b, points):
    # Work in the original coordinates. All order changes occur at bisectors.
    breaks = {a, b}
    for x, y in combinations(points, 2):
        m = (x + y) / 2
        if a < m < b:
            breaks.add(m)
    cuts = sorted(breaks)
    total = F(0)
    for x, y in zip(cuts, cuts[1:]):
        w = min(points, key=lambda z: abs(x + y - 2 * z))
        total += ((y - w) ** 3 - (x - w) ** 3) / 3
    return total


def block(a, b, z):
    return (b - a) ** 3 / 12 + (b - a) * (z - (a + b) / 2) ** 2


def cost(a, b, c, d, p, points):
    return (p * integrate(a, b, points) / (b - a)
            + (1 - p) * integrate(c, d, points) / (d - c))


def split(length, z, u):
    s = min(length, max(F(0), (z + u) / 2))
    return block(F(0), s, z) + block(s, length, u)


def main():
    lengths = [F(1, 5), F(1), F(9, 4)]
    grid = [F(0), F(1, 3), F(1)]
    counts = {"pairs": 0, "triples": 0, "trials": 0, "cuts": 0}
    for left, right, gap in product(lengths, repeat=3):
        b, c = F(-1, 7), F(-1, 7) + gap
        a, d = b - left, c + right
        for p in (F(1, 100), F(1, 2), F(99, 100)):
            q = 1 - p
            def loss(*points):
                return cost(a, b, c, d, p, points)
            check(loss(b - left/2, c + right/2)
                  <= (p*left**2 + q*right**2)/12, "pair trial")
            check(loss(b - left/2, c + right/4, c + 3*right/4)
                  <= p*left**2/12 + q*right**2/48, "triple trial")
            counts["trials"] += 2
            for f in (F(1, 10), F(1, 2), F(9, 10)):
                z = b + gap * f
                for v in (z, (z+c)/2, c, 2*c-z, d, 2*d-z, 2*d-z+1):
                    value = loss(z, v)
                    check(value == p*block(F(0), left, b-z)/left
                          + q*split(right, z-c, v-c)/right, "pair cut")
                    check(value == cost(-d, -c, -b, -a, q, (-z, -v)), "pair reflection")
                    counts["pairs"] += 1
                for i, j in product(grid, repeat=2):
                    u, v = b - i*left, c + j*right
                    value = loss(z, u, v)
                    check(value == p*split(left, b-z, b-u)/left
                          + q*split(right, z-c, v-c)/right, "triple cuts")
                    check(value == cost(-d, -c, -b, -a, q, (-z, -v, -u)), "triple reflection")
                    counts["triples"] += 1
    for length, k in product(lengths, range(33)):
        s = length * k/96
        h = (length - 3*s)/2
        check((-h + (s+length)/2)/2 == s, "bisector")
        check(s*(s+2*h) == length**2/8 - 2*(s-length/4)**2, "moment")
        counts["cuts"] += 1
    check(F(7, 8)**3 - F(7, 12) == F(133, 1536) > 0, "strict contradiction")
    print("Exact checks passed", counts)


if __name__ == "__main__":
    main()
