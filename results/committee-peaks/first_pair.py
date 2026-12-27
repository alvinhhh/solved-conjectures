#!/usr/bin/env python3
"""Independent, bounded, standard-library checks of the section 3 asymptotic.

Run with python3 -IB first_pair.py
These finite checks supplement the proof in PROOF.md; they do not prove limits.
"""

from decimal import Decimal as Dec, ROUND_FLOOR, getcontext
from fractions import Fraction as Q
import heapq
import math

getcontext().prec = 80


def check(condition, label):
    if not condition:
        raise SystemExit("FAIL: " + label)


# Truncated formal power series, with rational coefficients.
def add(a, b, size):
    return [(a[i] if i < len(a) else Q(0))
            + (b[i] if i < len(b) else Q(0)) for i in range(size)]


def mul(a, b, size):
    out = [Q(0)] * size
    for i, x in enumerate(a):
        for j, y in enumerate(b):
            if i + j < size:
                out[i + j] += x * y
    return out


def scale(a, c):
    return [x * c for x in a]


def inverse(a, size):
    check(a[0] != 0, "formal inverse has nonzero constant")
    out = [1 / a[0]]
    for i in range(1, size):
        out.append(-sum(a[j] * out[i-j]
                        for j in range(1, min(i+1, len(a)))) / a[0])
    return out


def log_unit(a, size):
    check(a[0] == 1, "formal logarithm is normalized")
    v = add(a, [Q(-1)], size)
    out, power = [Q(0)] * size, [Q(1)]
    for j in range(1, size):
        power = mul(power, v, size)
        out = add(out, scale(power, Q((-1)**(j+1), j)), size)
    return out


def log_linear(c, size):
    return [Q(0)] + [-Q(c)**j / j for j in range(1, size)]


lam_over_u = [Q(1, j+1) for j in range(4)]
check(inverse(lam_over_u, 4) == [Q(1), Q(-1, 2), Q(-1, 12), Q(-1, 24)],
      "k=1 reciprocal logarithm through cubic order")
first = scale(log_linear(2, 4)[1:], Q(1, 2))
second = scale(add(add(log_linear(2, 4), log_linear(3, 4), 4),
                   scale(log_linear(1, 4), -1), 4)[1:], Q(1, 2))
check(first == [Q(-1), Q(-1), Q(-4, 3)], "first powered logarithm")
check(second == [Q(-2), Q(-3), Q(-17, 3)], "second powered logarithm")
# Exponentiating A*t*u+B*t*u^2 gives coefficients A*t and B*t+A^2*t^2/2.
check([-2*first[1], second[1]] == [Q(2), Q(-3)], "p coefficient of u")
check([-2*first[2], -first[1]**2, second[2], second[1]**2/2]
      == [Q(8, 3), Q(-1), Q(-17, 3), Q(9, 2)], "p coefficient of u^2")
yjet = [Q((-1)**j, 2*math.factorial(j)) for j in range(4)]
vjet = add([Q(1)], scale(yjet, -1), 4)
check(log_unit(scale(vjet, 2), 4) == [Q(0), Q(1), Q(-1), Q(1)],
      "log(1-exp(-L-z)) plus L through z^3")
Ajet = mul(add(scale(yjet, 2), scale(mul(yjet, yjet, 3), -3), 3),
           inverse(mul(vjet, vjet, 3), 3), 3)
check(Ajet == [Q(1), Q(0), Q(-4)], "h(L), h'(L), and h''(L) jet")
y = Q(1, 2)
p0 = (1-y)**2
check((2*y-3*y*y)/p0 == 1, "first logarithmic correction at L")
B_at_L = [(Q(8, 3)*y-Q(17, 3)*y*y)/p0,
          (-y+Q(9, 2)*y*y)/p0]
check(B_at_L == [Q(-1, 3), Q(5, 2)], "second probability correction at L")
check([-B_at_L[0]/2, -(B_at_L[1]-Q(1, 2))/2]
      == [Q(1, 6), Q(-1)], "j(L)=L^2/6-L^3")
print("PASS: exact rational Taylor coefficients and local derivative jets")


# Rational interval arithmetic, including a rigorous atanh-series bound for log 2.
def interval(x):
    return (Q(x), Q(x))


def ia(a, b):
    return (a[0]+b[0], a[1]+b[1])


def neg(a):
    return (-a[1], -a[0])


def sub(a, b):
    return ia(a, neg(b))


def im(a, b):
    ends = [x*y for x in a for y in b]
    return (min(ends), max(ends))


def divide(a, b):
    check(b[0]*b[1] > 0, "interval denominator excludes zero")
    return im(a, (1/b[1], 1/b[0]))


def contained(a, lo, hi, label):
    check(Q(lo) < a[0] <= a[1] < Q(hi), label)


terms = 64
lower = 2*sum((Q(1, 3)**(2*j+1))/(2*j+1) for j in range(terms))
tail = 2*Q(1, 3)**(2*terms+1)/((2*terms+1)*(1-Q(1, 9)))
Li = (lower, lower+tail)
one, two, four = interval(1), interval(2), interval(4)
Di = sub(one, Li)
L2i = im(Li, Li)
bi = divide(Li, im(two, Di))
ai = sub(sub(bi, one), divide(Li, two))
Ti = divide(ia(sub(divide(L2i, four), im(L2i, Li)),
               divide(L2i, im(four, Di))), Di)
one_minus_a2 = sub(one, im(ai, ai))
Ri = sub(one_minus_a2, Ti)
left_i = neg(divide(Ri, im(two, sub(one, ai))))
right_i = divide(Ri, im(two, ia(one, ai)))
rho_i = divide(Ri, im(two, one_minus_a2))
contained(ai, '-0.218', '-0.217', "rigorous a interval")
contained(Ti, '0.581', '0.583', "rigorous T interval")
contained(Ri, '0.371', '0.372', "positive R")
contained(left_i, '-0.152433874903823423142193677499',
          '-0.152433874903823423142193677497', "left endpoint")
contained(right_i, '0.236988299064466909472581473360',
          '0.236988299064466909472581473362', "right endpoint")
contained(rho_i, '0.194711086984145166307387575429',
          '0.194711086984145166307387575431', "density")
print("PASS: rigorous rational intervals for signs, endpoints, and density")

L = Dec(2).ln()
D = 1-L
s = L/2
b = L/(2*D)
a = b-1-s
T = (L*L/4-L**3+L*L/(4*D))/D
R = 1-a*a-T
left, right = -R/(2*(1-a)), R/(2*(1+a))
rho = R/(2*(1-a*a))
check(abs(rho-(2+L-5*L*L)/(2*(4-4*L-L*L))) < Dec('1e-75'),
      "independent simplified density expression")


def floor(x):
    return int(x.to_integral_value(rounding=ROUND_FLOOR))


def distance(x, step):
    z = x/step
    return step*min(z-floor(z), floor(z)+1-z)


def exact_value(m, k, n):
    M = Dec(m)
    if k == 1:
        p = 1-((M-1)/M)**n
    else:
        p = 1-2*((M-2)/M)**n+(((M-2)*(M-3))/(M*(M-1)))**n
    check(0 < p <= 1, "probability lies in (0,1]")
    return -(Dec(n)/M)*p.ln()


def critical2(m):
    M = Dec(m)
    A = M/2*((M-2)/M).ln()
    B = M/2*(((M-2)*(M-3))/(M*(M-1))).ln()
    t = L-b/M
    for _ in range(20):
        q, r = (A*t).exp(), (B*t).exp()
        p, p1, p2 = 1-2*q+r, -2*A*q+B*r, -2*A*A*q+B*B*r
        first = -(p.ln()+t*p1/p)/2
        second = -p1/p-t*(p2/p-(p1/p)**2)/2
        check(second < 0 and 0 < t < 2, "continuous critical point stays concave")
        if abs(first) < Dec('1e-65'):
            return t
        t -= first/second
    raise SystemExit("FAIL: continuous critical-point iteration did not converge")


def bracket_peak(m, k):
    if k == 1:
        center = L/(-(1-Dec(1)/m).ln())
    else:
        center = Dec(m)*critical2(m)/2
    n = floor(center)
    options = [(exact_value(m, k, j), j) for j in {n, n+1} if j >= 1]
    check(bool(options), "positive bracketing loads exist")
    return max(options)


small_ms = [6, 8, 10, 12, 16, 20, 24, 32, 48, 64, 96, 128, 256]
for m in small_ms:
    for k in (1, 2):
        full = max((exact_value(m, k, n), n) for n in range(1, 4*m+1))
        local = bracket_peak(m, k)
        check(abs(full[0]-local[0]) < Dec('1e-65'), "global scan agrees with brackets")
        # For n>=4m these decreasing union-bound envelopes control the entire tail.
        z = Dec(4*k)
        tail_bound = -(z/k)*(1-Dec(k)*(-z).exp()).ln()
        check(tail_bound < full[0], "entire omitted infinite load tail excluded")
check(bracket_peak(12, 1)[1] == 8 and bracket_peak(12, 2)[1] == 4,
      "m=12 integer maximizing loads")
check(bracket_peak(12, 1)[0] > bracket_peak(12, 2)[0], "m=12 reversal")
print("PASS: exact-formula global scans for 13 m values, with infinite-tail bounds")


# Search only a bounded one-dimensional rotation; retain a few difficult phases.
N = 100000
heaps = [[] for _ in range(4)]
bins = [0]*20
count = 0
Lf, af, bf, leftf, rightf = map(float, (L, a, b, left, right))
for r in range(1, N+1):
    m = 2*r
    x = (m*Lf-(bf-1)+1) % 2-1
    bins[min(19, int((x+1)*10))] += 1
    count += leftf < x < rightf
    c1, c2 = m*Lf-float(s), (m*Lf-bf)/2
    hard = [abs(c1-math.floor(c1)-0.5), abs(c2-math.floor(c2)-0.5),
            abs(x-leftf), abs(x-rightf)]
    for heap, gap in zip(heaps, hard):
        heapq.heappush(heap, (-gap, m))
        if len(heap) > 6:
            heapq.heappop(heap)
check(abs(count/N-float(rho)) < 0.0005, "finite leading-sign frequency")
check(max(abs(v/N-0.05) for v in bins) < 0.001, "finite rotation histogram")
samples = {m for heap in heaps for _, m in heap}
samples.update([32, 64, 128, 256, 1000, 10000, 100000, 1000000, 100000000])
samples.update(range(200, 600, 2))
max_residual = [Dec(0), Dec(0)]
max_center_residual = Dec(0)
for m in sorted(samples):
    M = Dec(m)
    p1, _ = bracket_peak(m, 1)
    p2, _ = bracket_peak(m, 2)
    q1 = L*L-L*L/(2*M)+(-L*L/12-D*distance(M*L-s, 1)**2)/(M*M)
    q2 = L*L-L*L/(2*M)+(L*L/6-L**3+L*L/(4*D)
                           -D*distance(M*L-b, 2)**2)/(M*M)
    for k, (value, approximation) in enumerate(((p1, q1), (p2, q2))):
        residual = abs(value-approximation)*M**3
        max_residual[k] = max(max_residual[k], residual)
        check(residual < 10, "uniform cubic remainder stress check")
    leading = D*(distance(M*L-b, 2)**2-distance(M*L-s, 1)**2-T)
    scaled = M*M*(p1-p2)
    check(abs(scaled-leading)*M < 20, "difference remainder stress check")
    if abs(leading) > 20/M:
        check((p1 > p2) == (leading > 0), "stable sign away from endpoints")
    center_error = abs(critical2(m)-(L-b/M))*M*M
    max_center_residual = max(max_center_residual, center_error)
    check(center_error < 10, "critical-point displacement to second order")
print("PASS: rounding-boundary and sign-endpoint stress samples:", len(samples))
print("max m^3 absolute peak residuals:", *(str(x) for x in max_residual))
print("max m^2 critical-point residual:", max_center_residual)

# The piecewise endpoint algebra is checked on both sides and at its boundaries.
for numerator in range(-2000, 2001):
    x = Dec(numerator)/2000
    phi = (1-abs(x))**2-distance(x+a, 1)**2-T
    check((phi > 0) == (left < x < right), "full-circle endpoint selection")
for x in (left, right):
    phi = (1-abs(x))**2-distance(x+a, 1)**2-T
    check(abs(phi) < Dec('1e-75'), "leading function vanishes at each endpoint")
for x in (Dec('-0.238'), Dec('0.238')):
    check((1-abs(x))**2-T < 0, "outside-localization bound is strict")
print("PASS: full-circle sign geometry and both zero endpoints")
print("density =", rho)
print("left endpoint =", left)
print("right endpoint =", right)
print("leading-sign frequency for first", N, "even m =", Dec(count)/N)
print("ALL CHECKS PASSED")
