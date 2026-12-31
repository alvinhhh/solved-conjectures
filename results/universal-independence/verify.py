#!/usr/bin/env python3
"""Exact finite checks for PROOF.md, PROFILE.md and LIMIT.md.

Set x=a/a*.  All costs below are divided by a*, so the atomic profile
cost is sum(x theta)/2 + (sum(theta^2/(rho x)))^s/(2s), and the claimed
minimum over profiles is (s+1)/(2s).  Endpoint mass contributes no rho x.
These checks do not verify the asymptotic subset/count constructions.
"""

from fractions import Fraction as Q
from math import factorial


def require(condition, message):
    # Deliberately active under python -O.
    if not condition:
        raise RuntimeError(message)


def exp_bounds(z):
    """Rational bounds: Taylor sum and geometric bound on its positive tail."""
    z = Q(z)
    a = abs(z)
    terms = 32
    require(a < terms + 2, "exponential argument outside the checked range")
    term = total = Q(1)
    for k in range(1, terms + 1):
        term *= a / k
        total += term
    tail = term * a / (terms + 1) / (1 - a / (terms + 2))
    if z < 0:
        return 1 / (total + tail), 1 / total
    return total, total + tail


def simplex(parts, denominator):
    if parts == 1:
        yield (Q(1),)
        return
    for first in range(denominator + 1):
        for rest in simplex_integers(parts - 1, denominator - first):
            yield tuple(Q(k, denominator) for k in (first,) + rest)


def simplex_integers(parts, total):
    if parts == 1:
        yield (total,)
        return
    for first in range(total + 1):
        for rest in simplex_integers(parts - 1, total - first):
            yield (first,) + rest


def energy(s, x, r, theta):
    variance = sum((v * v / mass for v, mass in zip(theta, r)), Q(0))
    linear = sum((a * v for a, v in zip(x, theta)), Q(0)) / 2
    return linear + variance**s / (2 * s)


def check_profile(s, x, rho, cutoff, denominator=12):
    x, rho, cutoff = tuple(map(Q, x)), tuple(map(Q, rho)), Q(cutoff)
    require(len(x) == len(rho) and bool(x), "profile shape")
    require(all(a > 0 for a in x) and all(p > 0 for p in rho), "positive atoms")
    require(sum(rho) <= 1, "probability mass")
    r = tuple(p * a for p, a in zip(rho, x))
    u = tuple(max(cutoff - a, Q(0)) for a in x)
    j1 = sum((mass * v for mass, v in zip(r, u)), Q(0))
    j2 = sum((mass * v * v for mass, v in zip(r, u)), Q(0))
    require(j1 > 0 and j2 > 0, "nonempty optimizer support")
    variance = j2 / j1**2
    require(j1 == 2 * variance ** (s - 1), "cutoff equation")
    optimum = tuple(mass * v / j1 for mass, v in zip(r, u))
    require(sum(optimum) == 1, "optimizer normalization")
    value = cutoff / 2 - Q(2 * s - 1, 2 * s) * variance**s
    require(energy(s, x, r, optimum) == value, "profile value formula")
    base = Q(s + 1, 2 * s)
    require(value >= base, "worst-profile constant")

    # Cauchy--Schwarz gives energy >= saddle.  The power tangent gives
    # saddle >= value, including coordinates above the optimizer cutoff.
    points = 0
    grid_equalities = 0
    b0 = j2 / j1
    for theta in simplex(len(x), denominator):
        points += 1
        b = sum((v * t for v, t in zip(u, theta)), Q(0))
        v = sum((t * t / mass for t, mass in zip(theta, r)), Q(0))
        require(b * b <= j2 * v, "Cauchy--Schwarz")
        linear = sum((a * t for a, t in zip(x, theta)), Q(0)) / 2
        saddle = linear + b ** (2 * s) / (2 * s * j2**s)
        residual = b ** (2 * s) - b0 ** (2 * s)
        residual -= 2 * s * b0 ** (2 * s - 1) * (b - b0)
        require(residual >= 0, "power tangent")
        excess = sum((max(a, cutoff) * t for a, t in zip(x, theta)), Q(0))
        remainder = (excess - cutoff) / 2 + residual / (2 * s * j2**s)
        require(saddle - value == remainder >= 0, "saddle identity")
        actual = energy(s, x, r, theta)
        require(actual >= saddle >= value, "common-direction lower bound")
        if actual == value:
            grid_equalities += 1
            require(theta == optimum, "optimizer uniqueness on the grid")

    # F/a* >= base + log(1/q)/2 is equivalently
    # sum rho*x*exp(1-x+2*(F/a*-base)) >= 1.  Bound each exponential
    # from below with rationals; recognize the exact equality separately.
    gap = value - base
    certificate = sum(
        (p * a * exp_bounds(1 - a + 2 * gap)[0] for p, a in zip(rho, x)), Q(0)
    )
    require(certificate >= 1, "logarithmic stability bound")
    qlo = sum((p * a * exp_bounds(1 - a)[0] for p, a in zip(rho, x)), Q(0))
    qhi = sum((p * a * exp_bounds(1 - a)[1] for p, a in zip(rho, x)), Q(0))
    require(0 < qlo <= qhi <= 1, "q is in (0,1]")
    require(2 * gap >= 1 - qlo, "linear q-defect stability bound")
    if gap == 0:
        require(x == (Q(1),) and rho == (Q(1),), "equality profile")
    return points, grid_equalities, value, optimum


def main():
    profiles = points = equalities = sharpness = 0
    cutoff_examples = []
    for s in range(1, 5):
        c = Q(factorial(s), factorial(2 * s))
        require(2 * s * c > 0, "positive scale a*^(s+1)")
        for x in (Q(1, 2), Q(1), Q(2), Q(3)):
            result = check_profile(s, (x,), (1,), x + 2 / x**s)
            profiles += 1
            points += result[0]
            equalities += result[1]

        # All s: J1=2, J2=4, V*a*=1.  The largest atom is excluded.
        result = check_profile(s, (1, 3, 10), (Q(1, 3),) * 3, 4)
        require(result[2:] == (1 + Q(1, 2 * s), (Q(1, 2), Q(1, 2), Q(0))),
                "nonuniform cutoff example")
        cutoff_examples.append((s, str(result[2])))
        profiles += 1
        points += result[0]
        equalities += result[1]

        # Put eta at either endpoint and 1-eta at x=1.  Here q=1-eta.
        # gap/eta -> 1/2 proves sharpness of the logarithmic coefficient:
        # log(1/(1-eta)) >= eta, and gap <= eta/(2*(1-eta)^(s+1)).
        for eta in (Q(1, 4), Q(1, 16), Q(1, 64)):
            mass = 1 - eta
            result = check_profile(s, (1,), (mass,), 1 + 2 / mass**s)
            gap = result[2] - Q(s + 1, 2 * s)
            require(eta / 2 <= gap <= eta / (2 * mass ** (s + 1)),
                    "sharp stability coefficient squeeze")
            profiles += 1
            points += result[0]
            equalities += result[1]
            sharpness += 1

    print(f"PASS: {profiles} exact atomic profiles; {points} simplex points; "
          f"{equalities} grid optimizer equalities")
    print(f"PASS: {profiles} logarithmic and linear stability certificates; "
          f"{sharpness} endpoint-dilution sharpness checks")
    print("cutoff x=(1,3,10), rho=(1/3,1/3,1/3), D=4, theta=(1/2,1/2,0); "
          "F/a*: " + ", ".join(f"s={s}: {value}" for s, value in cutoff_examples))
    print("Finite checks only; no verification of asymptotic beta_t limits or count laws.")


if __name__ == "__main__":
    main()
