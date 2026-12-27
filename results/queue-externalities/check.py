"""Small rational checks of the tail constants. Run with python3 -B check.py."""
from fractions import Fraction as F

# Pareto(1, 3/2), arrival rate 1/6. Test the square of the stationary coefficient.
nu, scale, rate = F(3, 2), F(1), F(1, 6)
a = nu - 1
rho = rate * scale * nu / a
m = rate / (1 - rho)
H = m / a  # relative to u * bar G(u)
p = F(5, 8)
if not (a < p < nu / 2 < 1):
    raise AssertionError('Required: a < p < nu / 2 < 1')
EXa = nu / (nu - a)  # scale = 1
if not (rho == F(1, 2) and m == F(1, 3)):
    raise AssertionError('Required: rho == F(1, 2) and m == F(1, 3)')
if not (m * (EXa * H) ** 2 == F(1, 3)):
    raise AssertionError('Required: m * (EXa * H) ** 2 == F(1, 3)')

# Pareto(1/4, 2), arrival rate 1. At the crossover both terms matter.
nu, scale, rate = 2, F(1, 4), F(1)
EX = scale * nu / (nu - 1)
rho = rate * EX
m = rate / (1 - rho)
A = m * EX * m * scale**nu / (nu - 1)
D = scale**nu * m / 2
if not ((A, D, A + D) == (F(1, 8), F(1, 16), F(3, 16))):
    raise AssertionError('Required: (A, D, A + D) == (F(1, 8), F(1, 16), F(3, 16))')

# Same law, fixed n=1, v=1, x=2. Exact integration on intervals where
# q, h and min(q,h) are affine. Breaks include the crossing h = 1.
v, x = F(1), F(2)
T = x + v
C = (1 - rho) ** (-nu - 1)
I = [F(0)] * 3
for left, right in [(0, 1), (1, 2), (2, 3)]:
    q = int(v < F(left + right, 2) < T)
    y, z = [min(x, T - s) for s in (left, right)]
    for j, (b, c) in enumerate(((q, q), (y, z), (min(q, y), min(q, z)))):
        I[j] += F(right - left, 3) * (b*b + b*c + c*c)
if not (I == [2, F(20, 3), F(4, 3)]):
    raise AssertionError('Required: I == [2, F(20, 3), F(4, 3)]')
L, R, both = [rate * C * s for s in I]
if not ((L, R, both) == (16, F(160, 3), F(32, 3))):
    raise AssertionError('Required: (L, R, both) == (16, F(160, 3), F(32, 3))')
# Independent check via the two Poisson terms of JLB (75).
if not (R == rate * (v + x / (nu + 1)) * C * (rate * x) ** nu):
    raise AssertionError('Required: R == rate * (v + x / (nu + 1)) * C * (rate * x) ** nu')
# At threshold ux, divide by bar G(u(1-rho)/rate) or by bar G(ux(1-rho)/rate).
proper = R / x**nu / (rate / (1 - rho))**nu
extra_x = R / x**nu / (rate / (x * (1 - rho)))**nu
if not (proper == m * (v + x / (nu + 1)) == F(10, 3)):
    raise AssertionError('Required: proper == m * (v + x / (nu + 1)) == F(10, 3)')
if not (extra_x == F(40, 3)):
    raise AssertionError('Required: extra_x == F(40, 3)')
print('Stationary coefficient squared 1/3. At nu=2, 1/8 + 1/16 = 3/16.')
print('Fixed-state LCFS, FCFS, joint coefficients:', L, R, both)
print('FCFS ratios without and with extra x:', proper, extra_x)

# Two remaining jobs with unit work and random service. Integrate x^j
# against Pareto density 1/(8 x^3) on each interval. None means infinity.
def integral(j, left, right):
    r = j - 2
    if r == 0 or (right is None and r >= 0):
        raise ValueError('Only convergent rational power integrals are used')
    end = 0 if right is None else F(right)**r
    return (end - F(left)**r)/(8*r)


tagged = (2/(1-rho))**nu
overlap = integral(1, 1, None) - integral(0, 1, None)
lcfs = tagged + C*(2*integral(1, scale, None) + 2*overlap)
pieces = (F(4,3)*integral(3, scale, 1),
          integral(0,1,2) + integral(3,1,2)/3,
          4*integral(1,2,None) - F(13,3)*integral(0,2,None))
simultaneous = tagged + C*sum(pieces)
if pieces != (F(1,8), F(17,192), F(35,192)):
    raise AssertionError(('two-job integral', pieces))
if (tagged, lcfs, simultaneous) != (16, 25, F(115,6)):
    raise AssertionError(('two-job constants', tagged, lcfs, simultaneous))
print('Two jobs with random service. LCFS and joint coefficients:', lcfs, simultaneous)
