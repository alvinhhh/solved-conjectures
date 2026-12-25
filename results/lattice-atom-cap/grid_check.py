#!/usr/bin/env python3
"""Exact sample checks for the distinct-step grid cutoff m*eps > 4.

Source: arXiv:2610.24197v2, Section 7 (third question), Example 4.2.
Law: mass at (t+1)/k, t in 0..2k-2.  For k=6: P = (2,2,1,1)/6 at t=2,5,7,9
(X-ray of the permutation (2,1,3,4,5,0)), W = (1,4,2,2,3)/12 at t=1,2,5,7,9,
mixture (1-eps)P + eps W.  For k>6: translate by 2(k-6), scale by 6/k, add 1/k
at t=2j, j<k-6.  A test on the grid of denominator km is u_0=0 with 0/1 adjacent
differences, V_t = min u_i+u_j over i+j+1 = m(t+1); it is violated when
E V > 2 * average(u).  Claim: a violated test exists iff m*eps > 4.
Integer arithmetic only; standard library only.
"""
import sys
from fractions import Fraction
from itertools import accumulate, product
from operator import add

PERM = (2, 1, 3, 4, 5, 0)
WP = ((2, 2), (5, 2), (7, 1), (9, 1))            # 6 P
WW = ((1, 1), (2, 4), (5, 2), (7, 2), (9, 3))    # 12 W
E = {(0, 2): 2, (1, 1): 2, (2, 0): 2, (3, 4): 1, (4, 3): 1, (4, 5): 2,
     (5, 2): 1, (5, 4): 1}
F = {(0, 1): 1, (0, 2): 1, (1, 0): 1, (1, 1): 1, (2, 3): 2, (3, 2): 1,
     (3, 4): 1, (4, 5): 2, (5, 0): 1, (5, 4): 1}
FAIL = []
OUT = []


def check(name, ok, info=""):
    OUT.append("%s %s%s" % ("ok  " if ok else "FAIL", name, (" | " + info) if info else ""))
    if not ok:
        FAIL.append(name)


def vmin(u, s):
    """min u_i+u_j over i+j=s inside the index range of u."""
    n = len(u)
    seg = u[max(0, s - n + 1):min(s, n - 1) + 1]
    return min(map(add, seg, seg[::-1]))


def gap(k, m, p, q, u):
    """Positive multiple (2*k*m*q) of E V - 2*avg(u) at eps = p/q."""
    off = 2 * (k - 6)
    v = lambda t: vmin(u, m * (t + 1) - 1)
    ident = sum(v(2 * j) for j in range(k - 6))
    np_ = sum(w * v(t + off) for t, w in WP)
    nw = sum(w * v(t + off) for t, w in WW)
    return 2 * m * q * ident + 2 * m * (q - p) * np_ + m * p * nw - 4 * q * sum(u)


def steps(n, pos):
    return [sum(1 for x in pos if x <= i) for i in range(n)]


def witness(k, m):
    b = (k - 6) * m
    return steps(k * m, [b + m, b + 2 * m, b + 4 * m - 1, b + 4 * m])


def marg(tab):
    return ([sum(c for (a, b), c in tab.items() if a == i) for i in range(6)],
            [sum(c for (a, b), c in tab.items() if b == i) for i in range(6)])


def diag(*tabs):
    d = [0] * 11
    for tab in tabs:
        for (a, b), c in tab.items():
            d[a + b] += c
    return d


def cert(m, u):
    """Lower certificate identities/inequalities for one k=6 test u."""
    nw = sum(w * vmin(u, m * (t + 1) - 1) for t, w in WW)
    e0 = sum(c * (u[m * a] + u[m * b + m - 1]) for (a, b), c in E.items())
    exc = (u[4 * m] - u[4 * m - 1]) - (u[3 * m] - u[3 * m - 1])
    flat = 2 * sum(u[m * a] + u[m * a + m - 1] for a in range(6))
    ok = e0 == flat + exc and exc <= 1
    tot = 0
    for r in range(m):
        fr = sum(c * (u[m * a + r] + u[m * b + m - 1 - r]) for (a, b), c in F.items())
        tot += fr
        ok = ok and 2 * nw <= e0 + fr
    return ok and tot == 4 * sum(u)


def main():
    # structure of the data
    xr = [0] * 11
    for i, j in enumerate(PERM):
        xr[i + j] += 1
    check("P is the X-ray of (2,1,3,4,5,0)", xr == [dict(WP).get(t, 0) for t in range(11)])
    w12 = [dict(WW).get(t, 0) for t in range(11)]
    check("W has mass 1 and mean 1", sum(w12) == 12 and sum((t + 1) * w for t, w in WW) == 72)
    check("table e marginals", marg(E) == ([2, 2, 2, 1, 3, 2], [2, 2, 3, 1, 2, 2]), str(marg(E)))
    check("table f marginals", marg(F) == ([2] * 6, [2] * 6))
    check("diagonal counts of e+f equal 24 W", diag(E, F) == [2 * w for w in w12], str(diag(E, F)))
    check("repeated test u=(0,1,2,2,4,4) violates W by 1/12 (k=6,m=1)",
          gap(6, 1, 1, 1, [0, 1, 2, 2, 4, 4]) == 1)

    # exhaustive distinct-step masks, k=6, m=1,2,3: no violation at eps in (0,1]
    for m in (1, 2, 3):
        n = 6 * m
        sp = [(m * (t + 1) - 1, w) for t, w in WP]
        sw = [(m * (t + 1) - 1, w) for t, w in WW]
        cnt = bad = cbad = cchk = 0
        mp = mw = None
        ratio = None
        for d in product((0, 1), repeat=n - 1):
            u = list(accumulate(d, initial=0))
            s = sum(u)
            gp = m * sum(w * vmin(u, x) for x, w in sp) - 2 * s    # 6m (E_P V - 2avg)
            gw = m * sum(w * vmin(u, x) for x, w in sw) - 4 * s    # 12m (E_W V - 2avg)
            cnt += 1
            if gp > 0 or gw > 0:
                bad += 1
            if mp is None or gp > mp:
                mp = gp
            if mw is None or gw > mw:
                mw = gw
            if gw > 2 * gp:
                r = Fraction(-2 * gp, gw - 2 * gp)                # zero of the gap in eps
                if ratio is None or r < ratio:
                    ratio = r
            if m < 3 or cnt % 29 == 0:
                cchk += 1
                if not cert(m, u):
                    cbad += 1
        check("k=6 m=%d all %d masks: no violation for 0<eps<=1" % (m, cnt), bad == 0,
              "max 6m*gapP=%s max 12m*gapW=%s least sign-change eps=%s (4/m=%s)"
              % (mp, mw, ratio, Fraction(4, m)))
        check("k=6 m=%d lower-certificate relations on %d masks" % (m, cchk), cbad == 0)

    # certificate relations on pseudo-random masks for larger m
    x = 12345
    cb = cn = 0
    for m in (4, 5, 7):
        for _ in range(300):
            d = []
            for _ in range(6 * m - 1):
                x = (x * 1103515245 + 12345) % 2147483648
                d.append((x >> 16) & 1)
            cn += 1
            if not cert(m, list(accumulate(d, initial=0))):
                cb += 1
    check("lower-certificate relations on %d sampled masks, m=4,5,7" % cn, cb == 0)

    # sharp upper witnesses
    tested = wrong = formula = 0
    for k in range(6, 12):
        for m in range(1, 13):
            u = witness(k, m)
            eps = {Fraction(1), Fraction(1, 2), Fraction(1, 97)}
            c = Fraction(4, m)
            for dlt in (Fraction(1, 10 ** 6), Fraction(1, 7 * m), Fraction(1, 1000)):
                eps.update((c - dlt, c, c + dlt))
            for e in sorted(eps):
                if not 0 < e <= 1:
                    continue
                p, q = e.numerator, e.denominator
                g = gap(k, m, p, q, u)
                tested += 1
                if (g > 0) != (m * p > 4 * q):
                    wrong += 1
                if g != m * p - 4 * q:
                    formula += 1
    check("witness steps (k-6)m+[m,2m,4m-1,4m]: violated iff m*eps>4, %d cases k=6..11 m=1..12"
          % tested, wrong == 0)
    check("witness gap equals (m*eps-4)/(2km) in all %d cases" % tested, formula == 0)

    # negative controls (each must behave as stated)
    e2 = dict(E)
    e2[(3, 4)] = 0
    e2[(3, 3)] = 1
    check("control: perturbed table e loses marginals and diagonals",
          marg(e2) != marg(E) and diag(e2, F) != diag(E, F))
    check("control: witness at exact cutoff m=5, eps=4/5 is not violated",
          gap(6, 5, 4, 5, witness(6, 5)) == 0)
    check("control: witness against pure P (eps=0) is not violated, m=8",
          gap(6, 8, 0, 1, witness(6, 8)) < 0)
    check("control: merged pair [m,2m,4m,4m] is not a distinct-step test",
          max(b - a for a, b in zip(steps(30, [5, 10, 20, 20]), steps(30, [5, 10, 20, 20])[1:])) == 2)
    check("control: witness at m=4, eps=1 is not violated (4 is not > 4)",
          gap(9, 4, 1, 1, witness(9, 4)) == 0)

    print("\n".join(OUT))
    if FAIL:
        print("FAIL (%d checks, %d failed)" % (len(OUT),len(FAIL)))
    else:
        print("PASS (%d checks)" % len(OUT))
    return 1 if FAIL else 0


if __name__ == "__main__":
    sys.exit(main())
