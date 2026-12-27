"""Exact rounding algorithms for a rational voting margin point.

Input: q >= 1 and n >= 1 weights >= 1, as integers or Fractions.
The promised margin is not checked by the algorithms. A winning
coalition has weight >= q, a losing one weight <= q-1.
Return (scale, quota, weights). The all-ones OR case of nearest_rule
has scale None, as it uses no rounding. No floating point is used.
"""

from dataclasses import dataclass
from itertools import combinations_with_replacement
from fractions import Fraction as F
from math import comb, factorial, floor, isqrt, lcm


def require(ok, message):
    if not ok:
        raise ValueError(message)


def inputs(q, weights):
    weights = tuple(weights)
    require(weights and all(type(x) in (int, F) and x >= 1
                            for x in (q,) + weights), "expected rational data >= 1")
    return F(q), tuple(map(F, weights))


@dataclass(frozen=True)
class Surd:
    """a + b sqrt(2), requiring rational coefficients."""

    a: F
    b: F = F(0)

    def __post_init__(self):
        for k in ("a", "b"):
            x = getattr(self, k)
            require(type(x) in (int, F), "non-rational coefficient")
            object.__setattr__(self, k, F(x))

    @staticmethod
    def of(x):
        return x if isinstance(x, Surd) else Surd(x)

    def __add__(self, x):
        x = self.of(x)
        return Surd(self.a + x.a, self.b + x.b)

    __radd__ = __add__

    def __neg__(self):
        return Surd(-self.a, -self.b)

    def __sub__(self, x):
        return self + (-self.of(x))

    def __rsub__(self, x):
        return (-self) + x

    def __mul__(self, x):
        if isinstance(x, Surd):
            return Surd(self.a*x.a + 2*self.b*x.b, self.b*x.a + self.a*x.b)
        return Surd(self.a*x, self.b*x)

    __rmul__ = __mul__

    def __truediv__(self, x):
        return Surd(self.a / x, self.b / x)

    def __floor__(self):
        c = lcm(self.a.denominator, self.b.denominator)
        a, b = int(self.a*c), int(self.b*c)
        u = isqrt(2*b*b)
        # For nonzero b, sqrt(2 b^2) is strictly between u and u+1.
        return (a + (u if b >= 0 else -u-1)) // c

    def __lt__(self, x):
        return floor(self - x) < 0

    def __gt__(self, x):
        return floor(x - self) < 0


def bounds(n):
    return Surd(2*n+1, -n-1), Surd(2*n-1, 1-n)


def fractional_primitive(y):
    m = floor(y)
    u = y - m
    return (m + u*u) / 2


def floor_integral(t, w):
    return t*t / 2 - sum(fractional_primitive(t*x)/x for x in w)


def floor_gain(t, w):
    return t - sum(x*t - floor(x*t) for x in w)


def interior_break(s, r, w):
    """At most one distinct breakpoint is possible at the final width."""
    for x in w:
        t = (floor(s*x) + 1) / x
        if t < r:
            return t
    return None


def floor_scale(w):
    n = len(w)
    if n == 1:
        return F(1)
    p = max(x.numerator for x in w)
    s, r = bounds(n)
    # Try a cheap candidate within 1/32 of the upper endpoint.
    candidate = F(floor(32*r), 32)
    if floor_gain(candidate, w) > 0:
        return candidate
    low, high = floor_integral(s, w), floor_integral(r, w)
    require(not high < low, "initial floor integral")
    while not (r - s)*p*p < 1:
        mid = (s + r) / 2
        value = floor_integral(mid, w)
        if value < low:
            s, low = mid, value
        else:
            r, high = mid, value
    require(not high < low, "floor bisection")
    jump = interior_break(s, r, w)
    if jump is not None and floor_gain(jump, w) > 0:
        return jump
    g = floor_gain(s, w)
    require(g > 0, "missing floor witness")
    end = min(r, s + g/sum(w))
    b = 1
    while True:
        t = F(floor(s*b) + 1, b)
        if t < end:
            return t
        b *= 2


def floor_rule(q, weights):
    q, w = inputs(q, weights)
    t = floor_scale(w)
    return t, floor(t*(q-1)) + 1, tuple(floor(t*x) for x in w)


def power_sums(m, k):
    """Sum powers 0 through k-1 over [0,m), oriented for negative m."""
    out = []
    for h in range(k):
        a = m**(h+1) - sum(comb(h+1, j)*s for j, s in enumerate(out))
        s, r = divmod(a, h+1)
        require(r == 0, "power recurrence")
        out.append(s)
    return out


def triangle(h, u):
    """Integral from 0 to u of v^h min(v,1-v) within one period."""
    if 2*u <= 1:
        return u**(h+2)/(h+2)
    return (u**(h+1)/(h+1) - u**(h+2)/(h+2)
            - F(1, 2**(h+1)*(h+1)*(h+2)))


def moments(y, k):
    """Oriented integrals from zero of y^h times distance to Z."""
    m = floor(y)
    v = y-m
    powers = power_sums(m, k)
    whole = [triangle(i, F(1)) for i in range(k)]
    part = [triangle(i, v) for i in range(k)]
    return [sum(comb(h, i)*(powers[h-i]*whole[i] + m**(h-i)*part[i])
                for i in range(h+1)) for h in range(k)]


def data(k, c):
    """On [c+i,c+i+1], output the monomial coefficients of the density."""
    a = [F(0)]*k
    rows = []
    for j in range(k):
        mul = F((-1)**j * comb(k, j), factorial(k-1))
        for h in range(k):
            a[h] += mul*comb(k-1, h)*(-c-j)**(k-1-h)
        rows.append(tuple(a))
    return rows


def nearest_integral(w, k, c):
    """Construct a cumulative weighted integral with the given density."""
    polynomials = data(k, c)
    counts = {}
    for x in w:
        counts[x] = counts.get(x, 0) + 1

    def primitive(t):
        a = [t**(h+2)/(h+2) for h in range(k)]
        for x, copies in counts.items():
            for h, m in enumerate(moments(t*x, k)):
                a[h] -= copies*m/x**(h+1)
        return a

    endpoints = [primitive(c+j) for j in range(k+1)]

    def piece(j, end):
        return sum(a*(v-u) for a, v, u in zip(polynomials[j], end, endpoints[j]))

    prefix = [F(0)]
    for j in range(k):
        prefix.append(prefix[-1] + piece(j, endpoints[j+1]))

    def cumulative(t):
        j = floor(t-c)
        if t == c+j:
            return prefix[j]
        return prefix[j] + piece(j, primitive(t))

    return cumulative


def nearest_gain(t, w):
    return t - sum(abs(floor(t*x+F(1, 2)) - t*x) for x in w)


def nearest_scale(w):
    n = len(w)
    k = max(1, (n-1).bit_length())
    s = F(n+1, 4) - F(k, 2)
    r = s + k
    if nearest_gain(r, w) > 0:
        return r
    integral = nearest_integral(w, k, s)
    low, high = integral(s), integral(r)
    require(high > low, "initial nearest integral")
    bound = 2*max(x.numerator for x in w)
    while (r-s)*bound**2 >= 1:
        mid = (s+r)/2
        value = integral(mid)
        if value > low:
            r, high = mid, value
        else:
            s, low = mid, value
    require(high > low, "nearest bisection")
    knot = interior_break(s, r, (2*x for x in w))
    t = max((x for x in (s, r, knot) if x is not None),
            key=lambda x: nearest_gain(x, w))
    require(nearest_gain(t, w) > 0, "missing nearest witness")
    return t


def nearest_rule(q, weights):
    q, w = inputs(q, weights)
    if q < 2:
        return None, 1, (1,)*len(w)
    t = nearest_scale(w)
    z = tuple(floor(t*x+F(1, 2)) for x in w)
    positive = sum(max(0, a-t*x) for a, x in zip(z, w))
    return t, floor(t*(q-1)+positive) + 1, z


# Independent tests. Exhaustive enumeration occurs only below this line.


def check(ok, message):
    if not ok:
        raise ArithmeticError(message)


def sign(a, b):
    # Exact sign oracle for a + b sqrt(2), independent of integer sqrt.
    if a*b >= 0:
        return (a+b > 0) - (a+b < 0)
    return (1 if a > 0 else -1)*((a*a > 2*b*b) - (a*a < 2*b*b))


def surds():
    tests = 0
    a, b = 1, 1
    for i in range(240):
        for x, y in ((a, -b), (-a, b), (a, b), (-a, -b), (a, 0), (0, b)):
            c = 1+i%7
            z = floor(Surd(F(x, c), F(y, c)))
            check(sign(x-c*z, y) >= 0 and sign(x-c*(z+1), y) < 0, "surd floor")
            tests += 1
        a, b = a + 2*b, a + b
    return tests


def integrate_line(left, right, slope, const, degree):
    return (slope*(right**(degree+2)-left**(degree+2))/(degree+2)
            + const*(right**(degree+1)-left**(degree+1))/(degree+1))


def dist_line(u):
    m = floor(u+F(1, 2))
    return (1, -m) if u >= m else (-1, m)


def direct_moment(t, j):
    a, b = min(F(0), t), max(F(0), t)
    knots = [a] + [F(i, 2) for i in range(-64, 65) if a < F(i, 2) < b] + [b]
    check(-32 <= a <= b <= 32, "knot oracle range")
    val = sum(integrate_line(l, r, *dist_line((l+r)/2), j)
              for l, r in zip(knots, knots[1:]))
    return val if t >= 0 else -val


def direct_density(c, k, t, w):
    """Split at *every* knot and integrate a linear function by parts."""
    knots = {c, t}
    for j in range(1, k):
        if c+j < t:
            knots.add(c+j)
    for x in w:
        for i in range(floor(2*c*x)+1, floor(2*t*x)+1):
            knots.add(i/(2*x))
    z = F(0)
    points = sorted(knots)
    for a, b in zip(points, points[1:]):
        def gain(s):
            return s - sum(min((s*x) % 1, (-s*x) % 1) for x in w)
        slope = (gain(b)-gain(a))/(b-a)
        for j in range(k+1):
            v = c+j
            if v > a:
                continue
            def antiderivative(s):
                return gain(s)*(s-v)**k/factorial(k) - slope*(s-v)**(k+1)/factorial(k+1)
            z += (-1)**j*comb(k, j)*(antiderivative(b)-antiderivative(a))
    return z


def direct_floor(a, b, w):
    knots = {a, b}
    for x in w:
        for m in range(floor(a*x)+1, floor(b*x)+1):
            knots.add(m/x)
    points = sorted(knots)
    return sum((r-l)*floor_gain((l+r)/2, w) for l, r in zip(points, points[1:]))


def calculus():
    counts = [0]*4
    for m in range(-13, 14):
        for j, z in enumerate(power_sums(m, 9)):
            check(z == (1 if m >= 0 else -1)*sum(t**j for t in range(min(m, 0), max(m, 0))),
                  "signed power sums")
            counts[0] += 1
    for t in [F(i, 7) for i in range(-47, 48, 3)] + [F(0), F(1, 2), F(5)]:
        for j, m in enumerate(moments(t, 7)):
            check(m == direct_moment(t, j), "distance moment")
            counts[1] += 1
    w = (F(1), F(3, 2), F(11, 3), F(7, 4))
    for k in range(1, 7):
        c = F(-5, 4)
        cumulative = nearest_integral(w, k, c)
        for s in (F(0), F(1, 7), F(3, 5), F(1)):
            t = c+k*s
            check(cumulative(t) == direct_density(c, k, t, w), "weighted gain integral")
            counts[2] += 1
            check(floor_integral(t, w)-floor_integral(c, w) == direct_floor(c, t, w),
                  "floor gain integral")
            counts[3] += 1
    return counts


def scores(w):
    out = [0]
    for x in w:
        out += [s+x for s in out]
    return out


def check_output(q, w, original, outcome, nearest):
    n = len(w)
    t, quota, z = outcome
    check(type(quota) is int and quota >= 1 and len(z) == n
          and all(type(x) is int and x >= 1 for x in z), "positive integer coordinates")
    if nearest:
        k = max(1, (n-1).bit_length())
        factor = F(n+3+2*k, 4)
        if q >= 2:
            check(type(t) is F and t <= factor-F(1, 2) and nearest_gain(t, w)>0,
                  "nearest scale")
            check(all(z[i] == floor(t*w[i]+F(1, 2)) for i in range(n)), "nearest formula")
        else:
            check(t is None and quota == 1 and z == (1,)*n, "OR")
    else:
        a, factor = bounds(n)
        check(type(t) is F and not a > t and not factor < t, "floor scale interval")
        check(n == 1 or floor_gain(t, w) > 0, "floor scale")
        check(quota == floor(t*(q-1))+1 and z == tuple(floor(t*x) for x in w), "floor formula")
    for initial, final in zip((q,)+w, (quota,)+z):
        check(not factor*initial < final, "component bound")
    new = scores(z)
    check(all((x >= q) == (y >= quota) for x, y in zip(original, new)), "coalition mismatch")
    return max(1, t.numerator.bit_length(), t.denominator.bit_length()) if t is not None else 0


def examples():
    count = coalitions = nonnull = 0
    pool = (F(1), F(6, 5), F(3, 2), F(2), F(11, 4))
    for n in range(1, 6):
        for w in combinations_with_replacement(pool, n):
            old = scores(w)
            vals = sorted(set(old))
            options = {v for u, v in zip(vals, vals[1:]) if v >= u+1}
            options.update(u+1 for u, v in zip(vals, vals[1:]) if v >= u+1)
            # The scale is independent of q. Include both boundary quotas and one near half the total.
            for q in sorted({min(options), max(options), min(options, key=lambda x: abs(2*x-vals[-1]))}):
                check(all(x <= q-1 or x >= q for x in old), "input promise")
                pivotal = all(any(old[m] < q <= old[m | (1 << i)]
                                   for m in range(1 << n)) for i in range(n))
                nonnull += int(pivotal)
                for flag, rule in enumerate((floor_rule, nearest_rule)):
                    check_output(q, w, old, rule(q, w), flag)
                    coalitions += len(old)
                count += 1
    return count, nonnull, coalitions


def large():
    # Exponentially many whole periods and nearly coincident jumps.
    bits = 128
    m = 1 << bits
    a, b = 1, 1
    for _ in range(76):
        a, b = a+2*b, a+b
    for w in ((F(m+1), F(m), F(m-1)),
              (F(m+1, m), F(m+3, m+1), F(2*m+5, m+2)),
              (F(a, b), F(2*b, a), F(1), F(2)),
              (F(11*m-1, 8*m),)*3, (F(22*m+1, 19*m),)*10,
              (F(1),)*9, (F(2), F(4), F(6), F(8), F(10), F(12))):
        q = sum(w) if w[-1] != 12 else F(22)
        old = scores(w)
        if w[0] == F(11*m-1, 8*m):
            check(floor_gain(F(floor(32*bounds(len(w))[1]), 32), w) < 0, "floor fallback")
        if len(w) == 10:
            check(nearest_gain(F(19, 4), w) < 0, "nearest fallback")
        sizes = [check_output(q, w, old, rule(q, w), i)
                 for i, rule in enumerate((floor_rule, nearest_rule))]
        print("case n", len(w), "max numerator bits", max(x.numerator.bit_length() for x in w),
              "scale bits", *sizes)


def controls():
    caught = 0
    w = (F(1), F(1), F(1))
    q = F(2)
    for i, rule in enumerate((floor_rule, nearest_rule)):
        t, r, z = rule(q, w)
        for bad in ((t, r+10, z), (t, r, (0,)+z[1:]), (F(100), r, z)):
            try:
                check_output(q, w, scores(w), bad, i)
            except ArithmeticError:
                caught += 1
        for quota, inputs in ((0, w), (2, ()), (2, [F(1, 2)]), (2.0, w)):
            try:
                rule(quota, inputs)
            except ValueError:
                caught += 1
    check(caught == 14, "missed negative control")
    return caught


if __name__ == "__main__":
    print("exact quadratic floors", surds())
    print("signed power / moment / weighted / floor integrals", *calculus())
    print("margin points / non-null / outcomes across both rules", *examples())
    large()
    print("negative controls", controls())
    print("PASS")
