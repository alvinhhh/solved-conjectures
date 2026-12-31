"""Verify the finite Hermite integral bound using exact polynomials and Arb."""

import json
import sys
from functools import lru_cache
from hashlib import sha256
from math import comb, factorial
from pathlib import Path

import flint
from flint import arb, arb_poly, arb_series, ctx, fmpq, fmpq_poly

GRID_SHA256 = "b4020fd60b2cbf06420c72dd59f2dadc019a3b11e882e3656917aa387e03de7e"
ORDER = 60
TOL_DEN = 10**12
RATIO_BOUND = fmpq(920127437, 10**9)


def unique_keys(items):
    result = dict(items)
    if len(items) != len(result):
        raise ValueError("Duplicate grid key")
    return result


def primitive(q):
    """Return C,A with q(t) = C + (t-1)A(t) - 2t A'(t)."""
    a = [0] * q.degree()
    v = 0
    for j in range(q.degree(), 0, -1):
        v = q[j] + (2*j + 1)*v
        a[j-1] = v
    return q[0] + v, fmpq_poly(a)


@lru_cache(maxsize=1)
def polynomial(m, k):
    a, b = fmpq_poly([1]), fmpq_poly([0, 1])
    for j in range(1, m):
        a, b = b, b.left_shift(1) - a*min(j, k)
    if b.degree() != m or b[m] != 1 or any(b.coeffs()[1::2]):
        raise ArithmeticError("Expected an even monic polynomial")
    p = fmpq_poly(b.coeffs()[::2])
    return p, primitive(p), primitive(p*p)


def exterior(m, p, first, second, tau, norm, tol):
    """Choose b and enclose the correction on x^2 >= b."""
    def acceptable(b):
        s = arb(p(b))*tau/norm
        if not s > 0:
            return False
        mass = arb(fmpq(b, 2)).sqrt().erfc()
        if not 2*(-s).exp()*mass < tol*tau*tau/4:
            return False
        return all(v > 0 for v in p(fmpq_poly([b, 1])).coeffs())

    lo, hi = 0, 4*m
    for _ in range(24):
        if acceptable(hi):
            break
        lo, hi = hi, 2*hi
    else:
        raise ArithmeticError("No certified cutoff")
    while hi-lo > 1:
        mid = (hi+lo)//2
        if acceptable(mid):
            hi = mid
        else:
            lo = mid

    b = hi
    u = arb(fmpq(b, 2))
    mass = u.sqrt().erfc()
    factor = 2*(u/arb.pi()).sqrt()*(-u).exp()

    def tail(pair):
        c, a = pair
        return arb(c)*mass + arb(a(b))*factor

    s = arb(p(b))*tau/norm
    value = -tail(second)/factorial(m) + 2*(tail(first)/norm/tau - mass/tau**2)
    error = 2*mass*(-s).exp()/tau**2
    return b, value + arb(0).union(error)


def correction(p, b, tau, norm, tol):
    """Enclose the signed nonlinear correction on 0 <= x^2 <= b."""
    scale = 1 / ((2*arb.pi()).sqrt()*tau**2)
    total = arb(0)
    stack = [(fmpq(0), fmpq(b))]
    nodes = 0
    while stack:
        nodes += 1
        if nodes > 6000:
            raise ArithmeticError("Subdivision limit exceeded")
        a, d = stack.pop()
        first = a == 0
        c, h = (a, d) if first else ((a+d)/2, (d-a)/2)
        if not first and c <= 2*h:
            stack.extend(((a, c), (c, d)))
            continue

        # s is the Taylor polynomial in t-c, with exact shift before scaling.
        x, w = arb(c), arb(h)
        q = p if first else p(fmpq_poly([c, 1]))
        s = arb_poly(q) * (tau/norm)
        co = s.coeffs()
        s0 = co[0]
        mag = arb_poly([abs(v) for v in co[1:]])
        weight = (2*w.sqrt() if first else 2*w) * scale
        allowed = tol*arb(d-a)/(2*b)

        def bound(radius):
            r = w*radius
            dv = mag(r)*r
            z = abs(s0) + dv
            e = (dv-s0).max(0)
            if not e < 2000:
                return None
            cubic = z**3/3 * e.exp()
            direct = 2*((dv-s0).exp()+1+z) + z*z
            t = x-r
            g = (-t/2).exp()
            if not first:
                g /= t.sqrt()
            return weight*g*cubic.min(direct)

        small = bound(1)
        if small is not None and small < allowed:
            total += arb(0, small.upper())
            continue
        large = bound(2)
        if large is None or not large < allowed * (1 << (ORDER-1)):
            mid = (a+d)/2
            stack.extend(((a, mid), (mid, d)))
            continue

        y = arb_series(s)
        f = 2*((-y).exp()-1+y)-y*y
        g = arb_series([-x/2, arb(-1)/2]).exp()
        if not first:
            g *= arb_series([x, 1]).rsqrt()
        v = f*g
        if v.prec < ORDER:
            raise ArithmeticError("Insufficient series precision")

        # Integrate against t^(-1/2) on the first panel and dt elsewhere.
        j0, step = (ORDER-1, 1) if first else ((ORDER-1)//2*2, 2)
        acc = arb(0)
        mul = w if first else w*w
        for j in range(j0, -1, -step):
            acc = acc*mul + v[j]/(2*j+1 if first else j+1)
        total += weight*acc + arb(0, (large/(1 << (ORDER-1))).upper())
    return total


def endpoint(m, k, j):
    """Return an exact rational upper bound for the normalized integral."""
    p, first, second = polynomial(m, k)
    if k == m and second[0] != factorial(m):
        raise ArithmeticError("Incorrect quadratic moment at zero")
    ell = fmpq(j, 8)
    # Wide panels can lose precision in exp(-s) - 1 + s.
    for bits in (168, 168 + max(128, int(-3*ell))):
        with ctx.workprec(bits):
            tau, norm = arb(ell).exp(), arb(factorial(m)).sqrt()
            tol = arb(1)/TOL_DEN
            if not (tau.is_finite() and tau > 0):
                raise ArithmeticError("Invalid endpoint")
            b, tail = exterior(m, p, first, second, tau, norm, tol)
            delta = arb(second[0]/factorial(m)-1) + tail
            delta += correction(p, b, tau, norm, tol)
            if delta.is_finite() and delta.rad() < tol:
                mantissa, exponent = delta.upper().man_exp()
                upper = 1 + fmpq(mantissa)*fmpq(2)**int(exponent)
                if upper >= RATIO_BOUND:
                    raise ArithmeticError(f"Uncertified bound for {(m, k, j)}")
                return upper
    raise ArithmeticError(f"Insufficient accuracy for {(m, k, j)}")


def endpoints():
    raw = Path(__file__).with_name("grid.json").read_bytes()
    if sha256(raw).hexdigest() != GRID_SHA256:
        raise ValueError("Unexpected grid digest")
    grid = json.loads(raw, object_pairs_hook=unique_keys)
    if type(grid) is not dict or set(grid) != {str(m) for m in range(2, 159, 2)}:
        raise ValueError("Incorrect set of degrees")
    for m in range(2, 159, 2):
        steps = grid[str(m)]
        if type(steps) is not list or not steps:
            raise ValueError(f"Missing intervals for m={m}")
        prev = None
        for pair in steps:
            if type(pair) is not list or len(pair) != 2:
                raise ValueError(f"Invalid pair for m={m}")
            k, j = pair
            if type(k) is not int or type(j) is not int or not 0 <= k <= m:
                raise ValueError(f"Invalid parameters for m={m}")
            if prev is None:
                if k != m:
                    raise ValueError(f"Expected the Hermite polynomial for m={m}")
            else:
                if j <= prev:
                    raise ValueError(f"Non-increasing grid for m={m}")
                yield m, k, prev
            yield m, k, j
            prev = j
        if not arb(fmpq(prev, 4)).exp()*comb(m, m//2) >= 1:
            raise ValueError(f"Incomplete coverage for m={m}")


def main():
    if len(sys.argv) != 1:
        raise ValueError("No command line arguments expected")
    if flint.__version__ != "0.9.0":
        raise RuntimeError("Requires python-flint 0.9.0")
    ctx.threads = 1
    ctx.prec = 128
    ctx.cap = ORDER
    rows = list(endpoints())
    if len(rows) != 821:
        raise ValueError("Incorrect endpoint count")
    _, (m, k, j) = max((endpoint(*row), row) for row in rows)
    print("PASS: 79 even degrees, 821 positive endpoints, ratio < 0.920127437"
          f" (largest upper bound at m={m}, k={k}, j={j}).")


if __name__ == "__main__":
    main()
