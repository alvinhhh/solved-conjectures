"""Run with python3 -IB eleven.py. No packages or files required."""
from itertools import zip_longest


class Poly(tuple):
    """Dense polynomial over F_3 in ascending order, with no trailing zeros."""

    def __new__(cls, coefficients):
        if isinstance(coefficients, int):
            coefficients = [coefficients]
        values = [c % 3 for c in coefficients]
        while values and values[-1] == 0:
            values.pop()
        return super().__new__(cls, values)

    def __add__(self, other):
        pairs = zip_longest(self, Poly(other), fillvalue=0)
        return Poly(x + y for x, y in pairs)

    __radd__ = __add__

    def __neg__(self):
        return Poly(-x for x in self)

    def __sub__(self, other):
        return self + (-Poly(other))

    def __rsub__(self, other):
        return (-self) + other

    def __mul__(self, other):
        other = Poly(other)
        product = [0] * (len(self) + len(other))
        for i, x in enumerate(self):
            for j, y in enumerate(other):
                product[i + j] += x * y
        return Poly(product)

    __rmul__ = __mul__

    def __pow__(self, n):
        product = Poly(1)
        for _ in range(n):
            product *= self
        return product

    def derivative(self):
        return Poly(j * c for j, c in enumerate(self) if j)


def polynomial_checks():
    h = Poly([0, 1])
    L = (1 + h) * (1 + h**2)
    J = (h * (1 + h)**2 - 1)**2 + 1
    p = h**12
    s = L**4 - 1 - p
    if not (J + h**6 == -L**2):
        raise ArithmeticError('J + h**6 == -L**2')
    negative_reversal = 1 + 11*h + 44*h**2 + 88*h**3 + 88*h**4 + 32*h**5
    if not (negative_reversal == (1-h)*(1+h**2)**2):
        raise ArithmeticError('negative_reversal == (1-h)*(1+h**2)**2')
    if not (2*h**6 + h*negative_reversal**2 == s):
        raise ArithmeticError('2*h**6 + h*negative_reversal**2 == s')
    E = 1 - h**2 + h**3 - h**4 + h**6
    if not (s**2 - p == h**2 * (1 - h)**2 * L**4 * E):
        raise ArithmeticError('s**2 - p == h**2 * (1 - h)**2 * L**4 * E')
    if not (s.derivative() == (1 - h) * L**3):
        raise ArithmeticError('s.derivative() == (1 - h) * L**3')
    a = -(1 + h) * (1 - h)**4
    b = 1 + h**2
    if not (a**2 - b**2 * E == -h**5):
        raise ArithmeticError('a**2 - b**2 * E == -h**5')
    if not (h * L**4 * (a**2 + b**2 * E) == -((1 + p) * s + p)):
        raise ArithmeticError('h * L**4 * (a**2 + b**2 * E) == -((1 + p) * s + p)')
    if not (L**4 * a * b == (p - 1) * (1 - h) * L**2):
        raise ArithmeticError('L**4 * a * b == (p - 1) * (1 - h) * L**2')

    # Expand L*(a+b*v)^4 by repeated multiplication using v^2=E.
    C, B = L, Poly(0)
    for _ in range(4):
        C, B = C*a + B*b*E, C*b + B*a
    if not (C == L * (a**4 + b**4 * E**2)):
        raise ArithmeticError('C == L * (a**4 + b**4 * E**2)')
    if not (B == L * a * b * (a**2 + b**2 * E)):
        raise ArithmeticError('B == L * a * b * (a**2 + b**2 * E)')
    for poly, degree, target in [(C*E**4, 47, a), (B, 20, b)]:
        if not (len(poly) == degree + 1):
            raise ArithmeticError('len(poly) == degree + 1')
        if not (Poly(poly[1::9]) == target):
            raise ArithmeticError('Poly(poly[1::9]) == target')
        print('degree', degree, 'section', [(-1 if c == 2 else c) for c in poly[1::9]])
    print('All polynomial identities hold in F_3[h].')


def product(N, exponents, *, mod=3):
    """Direct expansion of products of f_d, including negative powers."""
    result = [1] + [0]*N
    for d, exponent in exponents.items():
        for j in range(d, N + 1, d):
            for _ in range(abs(exponent)):
                if exponent > 0:
                    for i in range(N, j-1, -1):
                        result[i] -= result[i-j]
                else:
                    for i in range(j, N+1):
                        result[i] += result[i-j]
            if mod:
                for i in range(j, N+1):
                    result[i] %= mod
    return result


def theta_check(N=800):
    # Integer identity (2), with r as the series variable and q=r^2.
    rhs = [0] + [4*c for c in product(N-1, {2:1, 22:1}, mod=None)]
    lhs = [0]*(N+1)
    # X=2x and Y=2y. Both even give theta3-theta4, both odd give -theta2.
    from math import isqrt
    bound = isqrt(4*N)
    for X in range(-bound, bound+1):
        for Y in range(-bound, bound+1):
            norm = X**2 + 11*Y**2
            if norm > 4*N or (X-Y) % 2:
                continue
            if not (norm % 4 == 0):
                raise ArithmeticError('norm % 4 == 0')
            if X % 2:
                lhs[norm//4] -= 1
            elif (X+Y) % 4:
                lhs[norm//4] += 2
    if not (lhs == rhs):
        raise ArithmeticError('lhs == rhs')
    print('Integer theta identity holds through r^%d.' % N)


def series_checks(last=200):
    N = 9*last + 8
    lhs = product(N, {1:1, 2:1, 11:-1, 22:-1})
    original = product(N, {2:1, 11:2, 3:1, 1:-2, 22:-1, 33:-1})
    if not (lhs == original):
        raise ArithmeticError('lhs == original')
    rhs = product(last, {33:1, 66:1, 11:-1, 22:-1})
    if not (lhs[8::9] == [0, 0] + [(-c) % 3 for c in rhs[:-2]]):
        raise ArithmeticError('lhs[8::9] == [0, 0] + [(-c) % 3 for c in rhs[:-2]]')
    lhs2 = product(N, {1:1, 2:1, 11:8, 22:8})
    rhs2 = product(last, {33:1, 66:1})
    if not (lhs2[8::9] == [0, 0] + [(-c) % 3 for c in rhs2[:-2]]):
        raise ArithmeticError('lhs2[8::9] == [0, 0] + [(-c) % 3 for c in rhs2[:-2]]')
    print('Both sections and the original generating function agree for n=0..%d (inputs to q^%d).' % (last, N))


if __name__ == '__main__':
    polynomial_checks()
    theta_check()
    series_checks()
