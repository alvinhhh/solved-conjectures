"""Exact numerical certificates for the two prefix-JR bound arguments.

Run with a standard Python 3 installation. These finite tests supplement the
proofs in THIRTEEN.md and ROOK.md. They do not quantify over all rankings.
"""

from fractions import Fraction as Q
from itertools import combinations, combinations_with_replacement, product


def require(condition, message):
    if not condition:
        raise ValueError(message)


def upper(E, gamma, y, kappa):
    require(all(isinstance(t, Q) and 0 < t < 1 for t in (E, gamma, y, kappa)),
            "use rational parameters in (0,1)")
    require(E < (1 + E) * y and 1 - E * (1/y - 1) > 0, "cutoff")
    require((1 - gamma) * (1 - y) <= kappa < y, "score discount")
    # For t = v-1 clear the positive denominator of kappa*gamma-E*t*g(v).
    A = E * (1-gamma) * y
    B = -E * (kappa*gamma + (1-gamma)*(1-y))
    C = kappa * gamma
    require(A > 0 and 4*A*C > B*B, "quadratic")
    # The logarithm series at s with the tail bounded geometrically.
    s = (1-gamma)/(1+gamma)
    require(0 < s < 1, "logarithm domain")
    log_cap = 2 * (s + s**3/3 + s**5/(5*(1-s**2)))
    margin = E - gamma - kappa**2/2 - y*log_cap
    require(margin > Q(1, 20000), "logarithmic estimate")
    return tuple(18900*t for t in (A, B, C)), log_cap, margin


def board():
    cells = tuple(product(range(4), repeat=2))
    return [frozenset(i for i, (a, b) in enumerate(cells)
                      if (r == a) != (c == b)) for r, c in cells]


def rook(sets, flat, increment):
    voters = range(16)
    require(len(sets) == len(set(sets)) == 16, "support count")
    require(all(len(S) == 6 and S <= set(voters) for S in sets), "support")
    require(all(sum(i in S for S in sets) == 6 for i in voters), "degree")
    require(all(sum(i in S and j in S for S in sets) == 2
                for i, j in combinations(voters, 2)), "codegree")
    require(all(len(S & T) == 2 for S, T in combinations(sets, 2)), "intersection")
    counts = 0
    maxima = []
    for ell in range(4):
        cap = (0, 6, 10, 13)[ell]
        alpha = (16, 10, 6, 0)[ell]
        largest = 0
        for selected in combinations_with_replacement(sets, ell):
            size = len(set().union(*selected))
            require(size <= cap and size <= 4*ell+2, "local union")
            require(alpha >= 6 + 3*(size - 5*ell), "local coefficient")
            largest = max(largest, size)
            counts += 1
        maxima.append(largest)
    # For ell >= 4 both inequalities follow at once from union size <= 16.
    require(16 <= 4*4+2 and 0 >= 6 + 3*(16-5*4), "large counts")
    certificates = 0
    for S, T in combinations(sets, 2):
        pair = S & T
        leftover = set(voters) - (S | T)
        require(len(leftover) == 6 and all(len(R & leftover) >= 2
                for R in sets if R != S and R != T), "complement")
        weights = [flat + increment*len(R & pair) for R in sets]
        require(all(0 <= x <= 1 for x in weights) and sum(weights) == Q(16, 5),
                "fractional committee")
        for i in voters:
            gain = sum(x for R, x in zip(sets, weights) if i in R) - 1 - int(i in pair)
            require(gain == Q(3, 40), "common improvement")
        certificates += 1
    # Both the leading coefficient and the constant are affine in theta.
    for theta in (Q(1, 6), Q(1, 5)):
        require((1-5*theta)*Q(6, 5) + 6*(theta-Q(1, 6)) == Q(1, 5),
                "global coefficient")
        require(8*(1-5*theta) + 48*(theta-Q(1, 6)) + 4*theta <= Q(12, 5),
                "exceptional loss")
    require(Q(1, 5)/Q(8, 3) == Q(3, 40), "normalization")
    return counts, maxima, certificates


def main():
    args = (Q(13, 15), Q(4, 7), Q(29, 60), Q(2, 9))
    poly, cap, margin = upper(*args)
    require(poly == (3393, -5707, 2400) and poly[1]**2-4*poly[0]*poly[2] == -2951,
            "printed coefficients")
    print("log cap", cap, "margin", margin, "discriminant", -2951)
    sets = board()
    flat, step = Q(1, 80), Q(1, 4)
    counts, maxima, certificates = rook(sets, flat, step)
    require((counts, maxima, certificates) == (969, [0, 6, 10, 13], 120), "coverage")
    print("local multisets", counts, "union maxima", maxima, "sharp challengers", certificates)
    failures = [
        (upper, (Q(6, 7), *args[1:])),
        (upper, (args[0], args[1], Q(9, 20), args[3])),
        (upper, (*args[:3], Q(11, 50))),
        (upper, (args[0], args[1], Q(483, 1000), args[3])),
        (upper, (*args[:3], Q(1, 4))),
        (rook, (sets[:-1] + [sets[0]], flat, step)),
        (rook, ([sets[0] | {0}] + sets[1:], flat, step)),
        (rook, (sets, Q(1, 79), step)),
        (rook, (sets, Q(1, 5), Q(0))),
    ]
    for check, bad in failures:
        try:
            check(*bad)
        except ValueError:
            continue
        raise RuntimeError("negative control passed")
    print("PASS, rejected", len(failures), "negative controls")


if __name__ == "__main__":
    main()
