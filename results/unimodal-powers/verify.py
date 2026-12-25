"""Exact finite checks of sliding averages, tilt witnesses and excluded intervals."""
from fractions import Fraction as Q
from itertools import product, combinations


def require(cond, detail):
    if not cond:
        raise ArithmeticError(detail)


def rising(values):
    return all(a <= b for a, b in zip(values, values[1:]))


def single_peak(values):
    # The level sets at all observed heights must be intervals.
    for level in set(values):
        ids = [i for i, v in enumerate(values) if v >= level]
        if ids[-1] - ids[0] + 1 != len(ids):
            return False
    return True


def slide():
    # A constant density in each dyadic bin, optionally one atom on a seam.
    # The seam can be placed between any increasing prefix and decreasing suffix.
    cases = 0
    for d in product(range(4), repeat=5):
        for k in range(6):
            if not (rising(d[:k]) and rising(d[k:][::-1])):
                continue
            for atom in (0, 13):
                if not any(d) and not atom:
                    continue
                # Entries at x=2^i; the reflected coordinate reverses the ends.
                for closed_right in (False, True):
                    cdf = []
                    for i in range(-6, 12):
                        p = sum(c * 2**j for j, c in enumerate(d) if j < i)
                        cdf.append(p + atom * (i > k or (closed_right and i == k)))
                    for h in range(1, 7):
                        # Lengths of [2^i,2^(i+h)] are proportional to 2^i.
                        v = [(b - a) << (18 - i)
                             for i, (a, b) in enumerate(zip(cdf, cdf[h:]))]
                        require(single_peak(v), (d, k, atom, closed_right, h, v))
                        cases += 1
    return cases


def tilts():
    # A continuous log density, affine on each bin of width 2 log 2.
    # Step slopes are integers. Use half-integer powers so heights are rational.
    cases = 0
    for slopes in product(range(-2, 3), repeat=5):
        all_good = True
        for twice_r in range(-5, 6):
            if not twice_r:
                continue
            exponents = [0]
            for s in slopes:
                exponents.append(exponents[-1] + 2 * s - twice_r)
            values = [Q(2) ** v for v in exponents]
            good = single_peak(values)
            # A bad tilt lies strictly between an earlier low and a later high slope.
            bad = any(2 * a < twice_r < 2 * b for a, b in combinations(slopes, 2))
            require(good != bad, (slopes, twice_r))
            all_good &= good
            cases += 1
        require(all_good == rising(slopes[::-1]), slopes)
    return cases


def gaps():
    # Prescribe any subset of seven interior level locations as good.
    # At level L(s), the sign of L(T(t))-L(s) is the sign of s-T(t).
    grid = [Q(i, 8) for i in range(9)]
    cases = 0
    for mask in range(128):
        fixed = [grid[i] for i in range(1, 8) if mask & 1 << (i-1)]
        ends = [Q(0)] + fixed + [Q(1)]
        for j in range(1, 32):
            s = Q(j, 32)
            if s == Q(1, 2):  # L(s)=0 is excluded from the test.
                continue
            signs = []
            for a, b in zip(ends, ends[1:]):
                # The only interior change of sign is at a+b-s, if in this gap.
                cut = a + b - s
                points = [a, cut, b] if a < cut < b else [a, b]
                for l, r in zip(points, points[1:]):
                    t = (l + r) / 2
                    image = a + b - t
                    require(a < image < b and image != s, (a, b, t))
                    signs.append(1 if image < s else -1)
            require(rising(signs[::-1]) == (s in fixed), (mask, s, signs))
            cases += 1
    return cases


if __name__ == "__main__":
    require(not single_peak([5, 1, 2]), "valley control")
    require(single_peak([1, 5, 5, 2]), "plateau control")
    print("sliding tests", slide())
    print("power tests", tilts())
    print("gap tests", gaps())
