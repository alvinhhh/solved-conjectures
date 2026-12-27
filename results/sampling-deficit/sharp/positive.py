"""Positive two-group products for n >= 21. Run with python3 -IB positive.py."""
from fractions import Fraction as Q

C = Q(33, 10)
R = Q(173, 100)


def log_hi(x):
    """Upper bound on log x for x >= 1, rounded out to a fixed denominator."""
    if not (x >= 1):
        raise AssertionError('Required: x >= 1')
    a, b = x.numerator, x.denominator
    e = a.bit_length() - b.bit_length()
    if b << e > a:
        e -= 1
    b <<= e
    y = Q(a-b, a+b)
    if not (0 <= y <= Q(1, 3)):
        raise AssertionError('Required: 0 <= y <= Q(1, 3)')
    tail = 2*y**11/(11*(1-y*y))
    out = e*Q(693148, 10**6) + sum(2*y**i/i for i in range(1, 11, 2)) + tail
    return Q(1 + int(10**9*out), 10**9)


def constants():
    # log 2 by the series for 2 atanh(1/3). log 3 > 1 by 2 atanh(1/2).
    y = Q(1, 3)
    if not (sum((2 * y ** i / i for i in range(1, 16, 2))) + 2 * y ** 17 / (17 * (1 - y * y)) < Q(693148, 10 ** 6)):
        raise AssertionError('Required: sum((2 * y ** i / i for i in range(1, 16, 2))) + 2 * y ** 17 / (17 * (1 - y * y)) < Q(693148, 10 ** 6)')
    if not (log_hi(Q(3)) < Q('1.1')):
        raise AssertionError("Required: log_hi(Q(3)) < Q('1.1')")
    if not ((2 * log_hi(Q(2))) ** 2 < 2):
        raise AssertionError('Required: (2 * log_hi(Q(2))) ** 2 < 2')

    # Rate inequality (A), including the two endpoints in w.
    if not (Q('.315') ** 2 < Q('.1') and Q('4.5') ** 2 < 21):
        raise AssertionError("Required: Q('.315') ** 2 < Q('.1') and Q('4.5') ** 2 < 21")
    if not (C * C < 21 * (R - 1) ** 2 and (1 + C / Q('4.5')) * Q('.49') < Q('1.1')):
        raise AssertionError("Required: C * C < 21 * (R - 1) ** 2 and (1 + C / Q('4.5')) * Q('.49') < Q('1.1')")
    for w in (Q('.315'), Q(1)):
        h = Q('.7')*w
        g = (1+w)**2/4
        F = Q('.35')*g/w*(1+Q('.7')*(1+w*w)/(2*(Q('4.5')*w-Q('.7'))))
        if not (Q('1.1') * g / h + (1 + C / Q('4.5')) * h + F < C):
            raise AssertionError("Required: Q('1.1') * g / h + (1 + C / Q('4.5')) * h + F < C")

    # Thin strip at U <= 1/256.
    if not (C * C / 256 + (R - 1) / 2 + R / 21 < Q(1, 2)):
        raise AssertionError('Required: C * C / 256 + (R - 1) / 2 + R / 21 < Q(1, 2)')
    if not (R / 256 * (1 + log_hi(Q(256, 6))) < (1 - log_hi(Q(2))) / 2):
        raise AssertionError('Required: R / 256 * (1 + log_hi(Q(256, 6))) < (1 - log_hi(Q(2))) / 2')


def invg(x):
    if not (0 <= x < 1):
        raise AssertionError('Required: 0 <= x < 1')
    return log_hi(1/(1-x))/x if x else 1


def speed(u, l, r):
    """Lower bound for J on [u,1/2] x [l,r], from (E) and (F)."""
    t = (l+r)/2
    z = (1-t*t)/(1-(1-t)*u)
    g = invg(u*z)*invg((1-u)*z)
    return max(1+l, min(z*(1-x*x*g)/(1-x)**2 for x in (l, r)))


def excluded(u, v, l, r):
    K = speed(u, l, r)
    if K >= R:
        return True
    h, H = u*(1-u), v*(1-v)
    A = (C*r/max(K-1, r))**2*H
    B = r/(K*(2-r))
    d = A/B
    x = A+B/(1+d/2+d*d/6+d**3/24)+R/(21*K)
    if x >= 1:
        return False
    q = max(2*h, l*(2-l))
    e = log_hi(1/(3*q)) if 3*q < 1 else 0
    y = R*H*(1-l)**2
    return 1-x-x*log_hi(1/x) >= y+min(y, R/(21*K))*e


def boxes():
    count = leaves = depth = 0
    area = Q(0)
    todo = [(Q(1, 256), Q(1, 2), Q(0), R-1, 0)]
    while todo:
        u, v, l, r, j = todo.pop()
        count += 1
        if excluded(u, v, l, r):
            area += (v-u)*(r-l)
            leaves += 1
            depth = max(depth, j)
            continue
        if j >= 12 or count >= 5000:
            raise AssertionError(('unresolved box', u, v, l, r))
        m, t = (u+v)/2, (l+r)/2
        todo.extend((a, b, c, d, j+1)
                    for a, b in ((u, m), (m, v)) for c, d in ((l, t), (t, r)))
    if not (area == (Q(1, 2) - Q(1, 256)) * (R - 1)):
        raise AssertionError('Required: area == (Q(1, 2) - Q(1, 256)) * (R - 1)')
    return count, leaves, depth


if __name__ == '__main__':
    constants()
    count, leaves, depth = boxes()
    print(f'Constants passed. {count} boxes visited, {leaves} leaves, maximum depth {depth}.')
