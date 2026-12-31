"""Verify the polynomial inequalities for the two-fifths bound with exact integers."""
from collections import defaultdict
from fractions import Fraction as Q
from math import comb, prod

E, M = Q(2, 5), Q(199, 500)
DEGREES = 4, 2, 5, 2
PARTS = 3, 4, 3, 6
# Row (i,j) gives [r^i q^j z^k](10^6 Y) in increasing k.
ROWS = {
    (0, 0): (159200, 398000, 0, 0, 0),
    (1, 0): (-276150, 104415, 586500, -135319, -125281),
    (1, 1): (1248048, -606462, -85404, -2909471, 2160804),
    (1, 2): (-1784803, 1089550, -1580658, 6015305, -3762048),
    (2, 0): (759679, -160231, -513491, -426043, 116217),
    (2, 1): (-3350433, 2916747, -8025861, 17636057, -8131421),
    (2, 2): (4540734, -6066584, 19859553, -33446331, 13573885),
    (3, 0): (-903094, 332743, -589762, 99567, 2012844),
    (3, 1): (3850762, -5446928, 25125106, -42229103, 17304762),
    (3, 2): (-4916784, 9676429, -43055838, 65000000, -25278852),
    (4, 0): (437051, 64315, 339042, -703695, -1008861),
    (4, 1): (-1657305, 2694375, -14857480, 26145884, -11525855),
    (4, 2): (1929327, -4887406, 24086291, -36327280, 14940034),
}


def check(ok, message):
    if not ok:
        raise ValueError(message)


class Poly(dict):
    """Sparse rational polynomial in r,q,z,x."""
    def __add__(self, other):
        p = Poly(self)
        for t, v in as_poly(other).items():
            p[t] = p.get(t, 0) + v
        return p

    __radd__ = __add__

    def __sub__(self, other):
        return self + (-1) * other

    def __rsub__(self, other):
        return other + (-1) * self

    def __mul__(self, other):
        p = defaultdict(int)
        for t, v in self.items():
            for s, w in as_poly(other).items():
                p[tuple(i+j for i, j in zip(t, s))] += v*w
        return Poly(p)

    __rmul__ = __mul__

    def derivative(self, axis):
        p = Poly()
        for t, v in self.items():
            if t[axis] and v:
                h = list(t)
                h[axis] -= 1
                p[tuple(h)] = t[axis]*v
        return p

    def over_r(self):
        p = Poly()
        for (i, j, k, l), v in self.items():
            if v:
                check(i > 0, "uncancelled pole")
                p[i-1, j, k, l] = v
        return p


def as_poly(v):
    return v if isinstance(v, Poly) else Poly({(0, 0, 0, 0): v})


def matrix(d, n):
    """Transform monomials to coefficients on n subintervals of [0,1]."""
    # At a shared endpoint the two coefficient rows are identical.
    rows = []
    for a in range(n):
        for j in range(0 if a == 0 else 1, d+1):
            rows.append([n**(d-k) * sum(
                comb(k,h) * a**(k-h) * (a+1)**h * comb(d-k,j-h)
                for h in range(max(0,j-d+k), min(j,k)+1)) for k in range(d+1)])
    check(len(rows) == n*d+1, "subdivision")
    return rows


def cube(p, degrees):
    coeff = {}
    for t, v in p.items():
        if v:
            check(all(0 <= i <= n for i, n in zip(t, degrees)), "degree")
            w = v * 125_000_000
            check(w.denominator == 1, "denominator")
            coeff[t] = w.numerator
    for axis, (d, n) in enumerate(zip(degrees, PARTS)):
        rows = matrix(d, n)
        out = defaultdict(int)
        for t, v in coeff.items():
            k = t[axis]
            for j, row in enumerate(rows):
                h = t[:axis] + (j,) + t[axis+1:]
                out[h] += v * row[k]
        coeff = out
    count = prod(n*d+1 for d, n in zip(degrees, PARTS))
    check(len(coeff) == count and min(coeff.values()) > 0, "nonpositive coefficient")
    return count, min(coeff.values())


def verify(rows, degrees=DEGREES):
    y = Poly({(i,j,k,0): Q(v, 10**6) for (i,j), row in rows.items()
              for k, v in enumerate(row) if v})
    r, q, z, x = [Poly({tuple(int(t == i) for t in range(4)): 1}) for i in range(4)]
    w = E + z
    check({t: v for t, v in y.items() if t[0] == 0} == M*w, "initial value")
    yr, yq, yz = [y.derivative(i) for i in range(3)]
    results = []
    for c in (0, 1):
        tau_yq = (1-c)*q*yq.over_r() - c*(1-q)*yq
        gap = (E+x)*(w*(y - (1-r)*yr - tau_yq) - (z-x)*(w*yz - y)
                     - E*w*(q + c*(1-q)) - E*q*(z-x)) - E*(x-c)*w*w
        results.append(cube(gap, degrees))
    return results


def controls():
    bad = [
        ({**ROWS, (0, 0): (159201, 398000)}, DEGREES, "initial value"),
        ({**ROWS, (1, 0): (10**6,)}, DEGREES, "nonpositive coefficient"),
        (ROWS, (3, 2, 5, 2), "degree"),
    ]
    for rows, degrees, reason in bad:
        try:
            verify(rows, degrees)
        except ValueError as exc:
            check(str(exc) == reason, "wrong rejection")
        else:
            raise ValueError("accepted damaged certificate")
    return len(bad)


if __name__ == "__main__":
    for step, (size, least) in zip(("score", "coverage"), verify(ROWS)):
        print(step, size, "coefficients, least", least)
    print(controls(), "negative controls passed")
