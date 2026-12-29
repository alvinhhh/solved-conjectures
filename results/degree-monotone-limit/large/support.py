"""Rational checks of the numerical margins in SUPPORT.md."""
from fractions import Fraction as F


def require(condition, label):
    if not condition:
        raise ArithmeticError(label)


alpha = F(11, 50)
delta_min, delta_max = F(".439"), F(".464")
M_max, per_leaf = F("1.545"), F(".194")
U_min, C_min = F(".317"), F(".591")
r_min, r_even, r_max = F(455, 316), F(139, 96), F(60, 41)


def weight(j):
    return 1 - (1 + alpha) / j


# These expressions are affine in r, so checking both endpoints suffices.
for r in (r_min, r_max):
    delta = r - 1
    M, U, C = 5 - 12 * r / 5, 5 - 16 * r / 5, 9 * r / 5 - 2
    cost = (2 - r, F(1, 2) - r / 5, F(5, 2) - 2 * r)
    v, h, s = cost
    require((2*v + h + 3*s, v + h + s, h - s, -2*v - 2*h)
            == (12 - 41 * r / 5, U, C, -M), "counting identity")
    require(delta_min < delta < delta_max and M < M_max, "delta, M")
    require(12 - 41*r / 5 < per_leaf and U > U_min and C > C_min, "U, C")
    require(U - alpha * delta > F(".214") > per_leaf, "missing leaf")
require(U_min + C_min > M_max / 3, "missing subtree")
require(weight(2) == F(".39") and weight(3) > F(".59"), "support charges")
require(3 * weight(2) * (r_even - 1) > M_max / 3, "three origins, even D")
require(3 * weight(2) * delta_min > M_max / 4, "three origins, odd D")
for penalty, target in [(M_max / 12, M_max / 3), (per_leaf, M_max / 4)]:
    require(2 * weight(2) * delta_min + U_min - penalty > target, "two origins")
for D, target in [(5, 3*M_max/4), (6, M_max)]:
    require(delta_min * (2*alpha + 4*weight(D)) > target, "one edge")
for leaves, u, g, b in [(4, 0, 0, 3), (3, 1, 0, 2), (2, 2, 0, 2), (2, 1, 1, 2)]:
    lower = (U_min*u + (C_min - delta_max*alpha)*g
             + delta_min*(alpha*(3*leaves + u) + F(".37")*b))
    require(lower > M_max, (leaves, u, g, b))
for D, target in [(5, 5*M_max/8), (6, M_max)]:
    require(delta_min * (6*alpha + 3*weight(D-1)) > target, "three-leaf star")
for D, delta, target in [(5, delta_min, 7*M_max/8), (8, r_even - 1, M_max)]:
    require(U_min + delta * (5*alpha + 2*weight(D-1)) > target, "three-vertex path")
print("All counting identities and rational margins passed.")
