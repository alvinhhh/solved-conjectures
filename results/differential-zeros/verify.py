"""Exact finite arithmetic accompanying certificates.md. No numerical quadrature."""

from fractions import Fraction as F
from itertools import product
from math import factorial


def require(condition, message):
    if not condition:
        raise ArithmeticError(message)


# The Laguerre equations are affine in (B,C) for fixed y and t. Check them
# on an affine basis. Degree-four identities require just five y values.
t = F(1, 4096)
require([factorial(1) - 1,
         factorial(2) - 2 * factorial(1) + 1,
         factorial(3) - 3 * factorial(2) + 3 * factorial(1) - 1]
        == [0, 1, 2], "shifted exponential moments")
for B, C in [(0, 0), (1, 0), (0, 1)]:
    for y in range(-2, 3):
        x = y + 1
        P = y**3 - (2+C)*y**2 + B*y + C
        q = x**2 - (2+C)*x + 3+B
        require(x*(2*x-2-C) + (1-x)*q == -P, "Laguerre differential equation")
        I = 1 / (y*y + t*t)
        J = y*I
        h = y*y*I
        U = B - t*t
        # Terms y and y^2 on the right integrate to 0 and 1.
        require(P*I == y + C*(I-h) - 2*h + U*J, "first moment reduction")
        require(y*P*I == y*y - (2+C)*y + h*U + 2*t*t*J + (1+t*t)*C*J,
                "second moment reduction")
h_min = F(3, 4)
require(t < 1 and 1-4*t > h_min, "h lower bound")
require((1+6*t*t)/h_min < 2 and 3*(1+t*t)/h_min < 8, "U bound")
c_bound = F(1, 50)
require((1/(9*t)-1-24)*c_bound > 8, "C bound")
require(t*t + (4*t+6*t*t+3*(1+t*t)*c_bound)/h_min < F(1, 4), "B bound")
disc_bound = (2+c_bound)**2 - 4*(2-F(1, 4))
require(disc_bound < 0, "discriminant")
print("Laguerre n=3: discriminant of Q'/3 <", disc_bound)

t = F(1, 256)
lower = F(1, 2) - t*t/2 - 12*t
require(1-t*t > F(1, 2) and lower > F(3, 8), "Hermite moment bounds")
require(F(3, 4)/lower < 2, "Hermite A bound")
# Check the affine parameter identities at basis points and at at least
# degree+1 distinct x values. All operations are rational.
for (A, B), x in product([(0, 0), (1, 0), (0, 1)], range(-3, 3)):
    a = F(10-5*A, 3)
    b = 3*a + 5*B
    P = x**5 - A*x**3 + B*x
    require(10*x**3 + 3*a*x - x*(5*x**4+3*a*x*x+b) == -5*P, "Hermite quintic")
    require(3*x - x*(3*x*x + 3*(1-A)) == -3*(x**3-A*x), "Hermite cubic")
print("Hermite n=5: moment denominator >", lower, "and A <", F(3, 4)/lower)
print("Hermite n=3: cubic identity verified")

# Centered Hermite, t = 1/16. Evaluate the affine bounds at the excluded endpoint.
t = F(1, 16)
M = F(32, 5)
N2 = 1-t*M
N4 = F(1, 2)-t*N2
N6 = F(3, 4)-t*N4
J1 = N4-F(3, 2)*N2
J2 = N6-5*N4+F(15, 4)*N2
require(J1 == -F(7, 16) and J2+F(3, 2)*J1 == F(3, 1280), "centered bounds")
require(t*t+F(3, 2)*t > 0 and -t*(t*t+F(7, 2)*t+F(3, 2)) < 0, "centered signs")
print("Centered Hermite n=5: J1 < -7/16 and J2 + (3/2) J1 > 3/1280")
