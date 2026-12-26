#!/usr/bin/env python3
"""Exact rational certificate for the finite range in Section 6.

Checks 6 <= p < 100 and max(5, ceil(p/2) + 1) <= k < 5*p.
All decimals are represented by rational numbers. Mathematical variable names
follow the proof; in geom, y is the absolute value of gamma, L is L-prime,
and al is alpha. In verify, y is signed gamma again.

Run with Python 3: python3 verify_uniform.py
The complete range is computationally expensive. Checks remain active with -O.
"""

from fractions import Fraction as Q
from math import isqrt
from functools import lru_cache


def root(t):
    """Return a rational strict upper bound for sqrt(t)."""
    return Q(isqrt(int(t * 10 ** 16)) + 1, 10 ** 8)


def beta(p, q, k):
    """Evaluate the proposed bound beta_q from the statement."""
    a, j = divmod(k - q, p)
    c = k - 2 * a - 1
    return 1 + Q(
        (q - 1) * (p - q - 1) * c * (c - 2),
        (p - 1) * c * (c - 2) + j * (p - j),
    )


def constants(p, q):
    """Return R, C, signed gamma, and lambda from Section 1."""
    R = Q(q * (p - q), p - 1)
    C = 4 * R / p
    y = Q(p - 2 * q, p - 2)
    la = Q(
        p * (p - 1) * (p - 2) * (p - 3),
        8 * q * (q - 1) * (p - q) * (p - q - 1),
    )
    return (R, C, y, la)


@lru_cache(None)
def geom(p, q, g):
    """Certify translation, exchange, and projection bounds (2), (5)."""
    R, C, y, la = constants(p, q)
    y = abs(y)
    n = 2 * q
    P = Q(p, p - 1)
    Q2 = Q(p, p - 2)
    # Section 6, first moments: retain the negative fourth-moment term.
    H = (2 - Q(n, p)) * root(
        (
            3 + Q(6, n - 1) + Q(9, (n - 1) * (n - 3))
            - (2 + Q(8, n - 1) + Q(18, (n - 1) * (n - 3))) / n
        ) * (n - 1) / n
    )
    if not (n >= 6 and (p != 7 or n == 6)):
        raise RuntimeError(f'invalid balanced slice size: p={p}, q={q}, n={n}')
    if p == 7:
        H = 8 * root(Q(3)) / 7
    # Section 6, translation: lower bounds derived from (2).
    L = H / C
    al = la * (C + 2 * y * (2 - Q(n, p)))
    b = p * Q2 / R
    D = P - Q2 ** 2 / (p * Q2 + 2 * Q2 - P)
    E = 2 * P - 4 * Q2 ** 2 / (p * Q2 + 4 * Q2 - 2 * P)
    # Section 3 component maximum, followed by six optional uses of (5).
    W = R - g
    v = W * (1 - (1 - 1 / W) / root(1 - 1 / W)) / 2
    m = p * v / W - 1
    delta = root(g + v - R / p)
    r = 1 - L * delta
    if r <= 0:
        return
    t = y * m / (2 * r)
    h = t + root(t * t + g * L * delta / r)
    for _ in range(6):
        X = g + h * h
        if P - 2 * Q2 * m - al * X <= 0:
            break
        h = min(
            h,
            y * m + L * X * root(
                1 / (P - 2 * Q2 * m + (la * H * H - al) * X)
            ),
        )
        h = Q(int(h * 100000) + 1, 100000)
    # Section 6, unit level: cover the allowed m_0 interval by bins.
    bins = 100 if p == 7 else 20
    for it in range(18 if p == 7 else 12):
        X = g + h * h
        if P - al * X - Q2 ** 2 / (2 * Q2 - P + al * R) <= 0:
            return
        step = root(X / R) / bins
        u = 0
        for i in range(bins):
            w = i * step
            A = X - R * w * w
            if not (
                A > 0
                and P - 2 * Q2 * (w + step) + (2 * Q2 - P) * w * w > 0
            ):
                raise RuntimeError(
                    f'nonpositive bin guard: p={p}, q={q}, g={g}, bin={i}'
                )
            u = max(
                u,
                y * (w + step) + L * A * root(
                    1 / (
                        P - 2 * Q2 * (w + step)
                        + (2 * Q2 - P) * w * w
                        + (la * H * H - al) * A
                    )
                ),
            )
        u = Q(int(u * 10000) + 2, 10000)
        if u <= h:
            if it == (17 if p == 7 else 11) or h - u < Q(1, 2000):
                break
        # The component maximum also satisfies the bound u.
        h = u
    else:
        return
    X = g + h * h
    if not (D > b * X and la * H * H >= al):
        raise RuntimeError(f'geometry positivity guard failed: p={p}, q={q}, g={g}')
    # Return to original columns: D_i, D_i + D_j, and (5) coefficients.
    dm = D - b * X
    ep = E - max(b, 2 * al) * X
    if not y:
        dm = D - b * g + min(0, b * (1 - 1 / (la * C * C)) - al) * X
        ep = E - b * g + min(0, b * (1 - 1 / (la * C * C)) - 2 * al) * X
    if dm <= 0 or b < al:
        return
    aa = L ** 2 * X / (D + (la * H ** 2 - al) * X)
    ss = y * y * X * p / (4 * R * dm)
    return (h, dm, ep, aa, ss)


def verify(p, q, k, geo, g):
    """Check the exchange bound and the strict contradiction in (8)."""
    if not geo:
        return 'geometry'
    h, dm, ep, aa, ss = geo
    if k - q >= 2 and ep <= (2 * h * p / (p - q)) ** 2:
        return 'exchange'
    R, C, y, la = constants(p, q)
    l = p - q + y
    K = k - y
    a, j = divmod(k - q, p)
    J = Q(j * (p - j), p)
    H = Q(p - 2 * j, p - 2)
    # Section 5 definitions and completion of the square in (8).
    T = K * K - 2 * H * K + J * p / (p - 1)
    F = (R - y * y) / T
    u = (y + F * H) / K
    be = R - F * J * p / (p - 1)
    ma = (
        1 - F * la * C * J
        - ((F - u) / C + F * Q(p - 2 * j, p) * y * la) ** 2 / (F * la)
    )
    X = g + h * h
    V = ((h + abs(y) * root(X / R)) * p / l) ** 2
    S = X * p / R
    if ma <= 0:
        return 'slack'
    # Allocate the nonnegative integer quadratic R_i between V and S.
    for r in (Q(4, 5), Q(1), Q(3, 5), Q(2, 5)):
        mV = mS = 0
        top = k - q + 1
        if p >= 13:
            # Endpoints and adjacent integers at each concave vertex suffice.
            ns = {1, 2, top}
            for A0, B0 in (
                (F, -2 * (F * (K - H) + u * l) / p),
                (0, F * H + (F - u) * y),
            ):
                penalty = r * F * dm / V if A0 else (1 - r) * F * dm / S
                if A0 < penalty:
                    center = (B0 + (2 * a + 3) * penalty) // (2 * (penalty - A0))
                    ns.update([center, center + 1])
        else:
            ns = range(1, top + 1)
        for n in ns:
            if n < 1 or n > top:
                continue
            Ri = (n - 1 - a) * (n - 2 - a)
            if n >= 2:
                mV = max(
                    mV,
                    F * n * n - 2 * (F * (K - H) + u * l) * n / p
                    - r * F * dm * Ri / V,
                )
            mS = max(
                mS,
                (F * H + (F - u) * y) * (n - 1 - Q(k - q, p))
                - (1 - r) * F * dm * Ri / S,
            )
        ms = be / p - mS
        mz = max(0, 1 - F + 2 * u + mV * (p / l) ** 2)
        # Section 6: Cauchy test, then the sharper p=7 endpoint test.
        if ms > 0 and mz * (aa / ma + ss / ms) < 1:
            return 'ok'
        if p == 7 and ms > 0 and (mz * aa < ma) and (mz * ss < ms):
            return 'ok'
    return 'dual'


def run(lo, hi):
    """Verify dimensions lo <= p < hi and return coverage counters."""
    pairs = signed_cases = 0
    for p in range(lo, hi):
        bad = []
        ks = range(max(5, (p + 1) // 2 + 1), 5 * p)
        # Section 6: B >= L - 1/5 and the shared gap for p >= 13.
        worst = min(
            max(beta(p, i, k) for i in {p // 2, (p + 1) // 2})
            for k in ks
        )
        if not worst >= Q(p // 2 * ((p + 1) // 2), p - 1) - Q(1, 5):
            raise RuntimeError(f'rounding bound failed: p={p}, worst={worst}')
        for k in ks:
            pairs += 1
            B = max((beta(p, i, k) for i in {p // 2, (p + 1) // 2}))
            for q in range(p // 2, 1, -1):
                g = Q(q * (p - q), p - 1) - B
                if g <= 0:
                    break
                # Test both signed masses, keeping the geometry mass q.
                for s in {q, p - q}:
                    if s > k:
                        continue
                    signed_cases += 1
                    if not beta(p, s, k) <= B:
                        raise RuntimeError(
                            f'central comparison failed: p={p}, k={k}, q={s}'
                        )
                    if p >= 13:
                        g = Q(q * (p - q), p - 1) - worst
                    msg = verify(p, s, k, geom(p, q, g), g)
                    if msg != 'ok':
                        bad.append((k, s, msg))
        if bad:
            raise RuntimeError(f'verification failed: p={p}, failures={bad[:10]}')
    return pairs, signed_cases


def main():
    pairs, signed_cases = run(6, 100)
    if pairs != 22089 or signed_cases != 43512:
        raise RuntimeError(
            f"unexpected coverage: {pairs} pairs, {signed_cases} signed cases"
        )
    print(f"Success: {pairs} pairs; {signed_cases} signed cases verified.")


if __name__ == "__main__":
    main()
