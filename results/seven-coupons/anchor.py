"""Rational checks for the near-partition comparison."""
from fractions import Fraction as Q


def require(condition, detail="certificate check failed"):
    if not condition:
        raise ArithmeticError(detail)


a, b, S, H = Q(1, 3), Q(2, 3), Q(2, 7), Q(3, 4)
B = Q(1, 4)


def power(n, x, y):
    """Degree n Bernstein coefficients of ((1-z)x + zy)^n."""
    return [x**(n-i) * y**i for i in range(n+1)]


def multiply(v, x, y):
    """Multiply by (1-z)x + zy, increasing the degree by one."""
    n = len(v)
    return [((n-i)*x*p + i*y*q)/n
            for i, p, q in zip(range(n+1), v+[0], [0]+v)]


def coefficients(k):
    d = power(k, 1-S*a, 1-S*b)
    e = multiply(power(k-1, 1-S*a, 1-S*b), 1-3*a/2, 1-3*b/2)
    p = power(k, B+S*(1-a), B+S*(1-b))
    v = [(1-x)/2 + k*S*y - 4*(z-B**k) + 3*H**k
         for x, y, z in zip(d, e, p)]
    upper = multiply(power(k, H+S*a, H+S*b), 1-a, 1-b)
    lower = multiply(power(k, H-S*(1-a), H-S*(1-b)), a, b)
    return [x-3*(y+z) for x, y, z in zip(multiply(v, 1, 1), upper, lower)]


def moment(t):
    return ((H+S*b)**t + (H-S*b)**t)/2


def check():
    lower = min(min(coefficients(k)) for k in range(3, 32))
    require(lower == Q(109, 24696))
    require((1-(1-S*a)**32)/2 > 4*(B+S*b)**32 + 3*(H+S*b)**32)
    for t in range(2, 7):
        require(4-3*moment(t) > (5-3*H**(t+1)-4*B**(t+1))/(1+H))
    require(4-3*moment(7) > 5/(1+H))
    print('Verified. Minimum Bernstein coefficient:', lower)


if __name__ == "__main__":
    check()
