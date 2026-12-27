"""Exact certificate for drawn triples on seven coupons. Python 3.10+."""
from collections import Counter
from fractions import Fraction as F
from functools import cache
from itertools import permutations, product


def require(condition, detail="certificate check failed"):
    if not condition:
        raise ArithmeticError(detail)



class Q:
    """a + b sqrt(249), with both coefficients rational."""

    def __init__(self, a, b=0):
        self.a, self.b = F(a), F(b)

    def __add__(self, x):
        if not isinstance(x, Q):
            x = Q(x)
        return Q(self.a + x.a, self.b + x.b)

    __radd__ = __add__

    def __neg__(self):
        return Q(-self.a, -self.b)

    def __sub__(self, x):
        return self + (-x)

    def __rsub__(self, x):
        return -self + x

    def __mul__(self, x):
        if not isinstance(x, Q):
            x = Q(x)
        return Q(self.a*x.a + 249*self.b*x.b, self.a*x.b + self.b*x.a)

    __rmul__ = __mul__

    def __truediv__(self, x):
        if not isinstance(x, Q):
            x = Q(x)
        norm = x.a*x.a - 249*x.b*x.b
        return self * Q(x.a/norm, -x.b/norm)

    def __pow__(self, n):
        require(n >= 0)
        return Q(1) if n == 0 else self * (self ** (n-1))

    def sign(self):
        a, b = self.a, self.b
        if b < 0:
            return -(-self).sign()
        if a >= 0:
            return int(a != 0 or b != 0)
        return 1 if 249*b*b > a*a else -1  # sqrt(249) is irrational


r = Q(-3, 1)/6
L = (240*r + 72*r*r)/(4+r)**4
c, d = (r*r/4 - 1)/3, -r/4
u, v = -(r+1)/3, -(r-1)/3
P = ((2-d)*L + (3-d*d)*L/2)/2
R = (2-d)*L - P
T = 6*(L-1) - d*d*L - 4*(u*P + v*R)
H = (6*(L-1) - d*c*L - 2*(u*P - v*R) - u*u*P - v*v*R)/2
U = F(23, 100)
V = (2-c)*L - U
G = (3-c*c)*L/2 - U + V
W = r*r*T/4 + r*H + U - L


def dec(*nums):
    return [F(n, 1000) for n in nums]


# Rows give a,b,... in the report. Columns follow lexicographic profile order.
coeff = {
    0: [(u, 1, *dec(-669, 1156), u, F(1156, 1000), 1),
        (v, -1, 0, F(135, 1000), -v, F(-135, 1000), 1)],
    1: [dec(-1771, -130, -692, 706, 308, 1490, 1367, -1949, 177, 232, -129, 533, 1638),
        dec(0, 0, 619, -579, 993, 0, 0, 0, 0, 0, -438, -364, 0),
        dec(0, -898, 0, -649, 0, -947, 0, 0, -1782, 0, -1066, 0, 0)],
    2: [(1, *dec(16, 16, -907, 634, -212, -212), -r/2, F(19, 1000), 0, 0),
        (0, 0, 0, 0, 0, 0, 0, -1, 0, 1, 1),
        dec(0, -691, 691, 0, 0, -566, 566, 0, 0, -1000, 1000),
        dec(0, 0, 0, 0, -922, -1789, 375, 1000, 0, 0, 0)],
    3: [(d, F(-340, 1000), c, 1), (0, F(538, 1000), 1, 0)]
}


def profiles(j):
    sizes = (j, 3-j, 3-j, 1+j)
    return [p for p in product(*(range(n+1) for n in sizes)) if sum(p) == 3]


table = {j: dict(zip(profiles(j), zip(*coeff[j], strict=True), strict=True))
         for j in range(4)}


@cache
def kernel(j, a, b, i, x, o):
    A, B = table[j][a], table[j][b]
    if j == 0:
        return P*A[0]*B[0] + R*A[1]*B[1]
    if j == 1:
        return Q(A[0]*B[0] + x*A[1]*B[1] + o*A[2]*B[2])
    if j == 2:
        return (T*A[0]*B[0] + H*(A[0]*B[1] + A[1]*B[0]) + U*A[1]*B[1]
                + V*A[2]*B[2] + W*i*A[3]*B[3])
    return L*A[0]*B[0] + G*i*A[1]*B[1]


def K(x, y, z, w):
    j = (x & y).bit_count()
    cells = x & y, x & ~y, y & ~x, 127 ^ (x | y)

    def profile(t):
        return tuple((t & cell).bit_count() for cell in cells)

    a, b, h = map(profile, (z, w, z & w))
    i, l, _, o = (cell.bit_count()*n - s*t for cell, n, s, t in zip(cells, h, a, b))
    return kernel(j, a, b, i, l, o)


def outcomes(rows=('',)*7):
    """Add one draw column at a time, keeping the seven coupon rows sorted."""
    if len(rows[0]) == 4:
        yield rows
        return
    groups = Counter(rows)
    for add in product(*(range(n+1) for n in groups.values())):
        if sum(add) == 3:
            yield from outcomes(tuple(t for (s, n), m in zip(groups.items(), add)
                                      for t in [s+'0']*(n-m) + [s+'1']*m))


def check():
    require((L - Q(-81297, 5229)/2048).sign() == 0)
    require(all(x.sign() > 0 for x in (L, P, R, T, V, G, W, U*T-H*H)))
    counts = Counter()
    unordered = {}
    triples = [i for i in range(128) if i.bit_count() == 3]
    for rows in outcomes():
        q = tuple(sum(1 << k for k, s in enumerate(rows) if s[i] == '1') for i in range(4))
        x, y, z, w = q
        slack = L - int(x | y | z | w == 127) - sum(K(*p) for p in permutations(q))/24
        good = any(all(t == m or not (t & m) for t in q) for m in triples)
        if good:
            require(slack.sign() == 0, rows)
        else:
            require((slack - F(1, 200)).sign() > 0, rows)
        counts[(x & y).bit_count(), good] += 1
        # Only for the secondary count. Every ordered representative was tested.
        key = min(tuple(sorted(tuple(s[i] for i in p) for s in rows))
                  for p in permutations(range(4)))
        unordered[key] = good
    require([(counts[j, True], counts[j, False]) for j in range(4)] == [
        (16, 74), (0, 257), (17, 178), (11, 24)])
    require(len(unordered) == 62 and sum(unordered.values()) == 10)
    print("577 ordered patterns checked. Up to draw order, 10 zero and 52 above 1/200.")


if __name__ == "__main__":
    check()
