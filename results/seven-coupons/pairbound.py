"""Exact scalar inequalities for PAIRBOUND.md. Python 3.10 or later."""

from fractions import Fraction as Q

H = Q(16, 35)
DELTA = Q(1, 32)
R = Q(4, 7)


def require(condition, where):
    if not condition:
        raise ArithmeticError(where)


def clipped_terms(k, h, upper):
    """B + C - f_k(x), represented by powers and affine multiples of powers."""
    u = 1 - h
    D = max(DELTA, H - h)
    d = D if upper else Q(0)
    x = min(Q(3, 7), max(Q(1, 3), h))
    w = (1 - x) / 4
    # Constant coefficient times a kth power.
    powers = (
        (2, u), (-2, h + d), (-1, 1 - 2*h + d),
        (3, 4*h/3), (-3, 2*h/3 + d),
        (-1, 1 - x), (-4, x + w), (3, x), (4, w),
    )
    # Affine coefficient times a (k-1)st power.
    products = ((k*d, u - D), (-k*d, h))
    return powers, products


def bernstein(k, left, right, upper):
    powers_l, products_l = clipped_terms(k, left, upper)
    powers_r, products_r = clipped_terms(k, right, upper)
    for i in range(k + 1):
        value = Q(0)
        for (c, x), (e, y) in zip(powers_l, powers_r, strict=True):
            require(c == e, 'nonconstant multiplier')
            value += c * x**(k-i) * y**i
        for (v, x), (w, y) in zip(products_l, products_r, strict=True):
            if i < k:
                value += Q(k-i, k) * v * x**(k-1-i) * y**i
            if i:
                value += Q(i, k) * w * x**(k-i) * y**(i-1)
        yield value


def check_clipped():
    cuts = (Q('.23'), Q(1, 3), Q('.40'), Q('.41'), Q('.42'),
            H - DELTA, Q(3, 7), Q(1, 2))
    require(Q('.77')**5 > Q(2, 3)**5 + 4*Q('.5')**5, 'low h')
    require(3*(Q(2, 3)**5 - Q('.38')**5) > 5*R**5, 'high h')
    count = 0
    for k in range(5, 20):
        for left, right in zip(cuts, cuts[1:]):
            require(left < right, 'clipped interval')
            for upper in (False, True):
                for i, value in enumerate(bernstein(k, left, right, upper)):
                    require(value > 0, (k, left, right, upper, i, value))
                    count += 1
    require(count == 2730, 'coefficient count')

    k = 20
    require(Q('.70')**k > Q(2, 3)**k + 4*Q('.5')**k, 'low tail')
    require(Q('.65')**k > 2*H**k + (H + Q('.10'))**k + 4*Q('.5125')**k,
            'lower middle tail')
    require(3*(Q('.60')**k - Q('.38')**k) > 5*R**k, 'high tail')
    require(Q(6, 7)**k + 3*Q(2, 3)**k < 1, 'middle tail at zero')
    require(k*DELTA*(Q('.51875')**(k-1) - Q('.45')**(k-1)) >
            2*Q('.48125')**k + 3*Q('.35')**k + H**k, 'middle tail at D')
    print(f'Clipped comparison passed with {count} positive Bernstein coefficients.')


def ratios(h, upper):
    u = 1 - h
    d = 2*(H - h) if upper else DELTA
    return d/u, (h + d)/u, (1 - 2*h + d)/u, (2*h/3 + d)/u


def check_balanced():
    require(Q('.65')**13 > 5*R**13, 'balanced low h')
    cuts = (Q('.35'), Q('.36'), Q('.39'), Q('.41'), Q('.42'), Q('.43'),
            H - DELTA/2)
    # Upper bounds in thousandths for [2-(1-s)^12]^(-1/11).
    # Each row covers the lower and upper d endpoints of one interval.
    bounds = ((968, 940), (967, 942), (966, 945),
              (966, 948), (965, 953), (965, 964))
    count = 0
    for a, b, row in zip(cuts[:-1], cuts[1:], bounds, strict=True):
        require(a < b, 'balanced interval')
        beta = Q(9, 4) if b <= Q('.43') else Q(2)
        for upper, numerator in zip((False, True), row, strict=True):
            lo, hi = ratios(a, upper), ratios(b, upper)
            require(all(0 <= t < 1 for t in lo + hi), (a, b, upper, 'ratios'))
            s = min(lo[0], hi[0])
            X, Y, Z = (max(lo[i], hi[i]) for i in (1, 2, 3))
            t = Q(numerator, 1000)
            require(t > 0 and t**11 * (2 - (1-s)**12) >= 1, (a, b, upper, 'root'))
            gain = 2*(2/(1+t))**11
            require(gain*(1-X**13) - Y**13 - 3*Z**13 > beta, (a, b, upper, beta))
            count += 1
    require(count == 12, 'ratio count')
    t = Q('1.0492')
    require(t**12 > Q(16, 9) and 7*(7/(3+4*t))**12 > 5, 'weighted minimum')
    print(f'Balanced comparison passed with {count} interval bounds.')


if __name__ == '__main__':
    check_clipped()
    check_balanced()
