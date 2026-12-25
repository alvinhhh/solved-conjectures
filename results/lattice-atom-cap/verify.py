#!/usr/bin/env python3
"""Check the atom examples and run the three independent grid calculations."""
from fractions import Fraction as F
from pathlib import Path
from subprocess import run
import sys


def require(ok, *details):
    if not ok:
        raise ValueError(details)


def hinges(k, x):
    """Slacks of all non-affine integer hinges, computed from the definitions."""
    ordinary = [
        sum(max(0, 2*i-j) for i in range(k))
        - sum(a*max(0, t-j) for t, a in enumerate(x))
        for j in range(1, 2*k-2)
    ]
    pairs = [(0, t) if t < k else (k-1, t+1-k) for t in range(2*k-1)]
    folded = [
        sum(a*(max(0, l-j)+max(0, r-j)) for a, (l, r) in zip(x, pairs))
        - 2*sum(max(0, i-j) for i in range(k))
        for j in range(1, k-1)
    ]
    return ordinary, folded


def check(k, x, cap, *, strict=False):
    require(len(x) == 2*k-1 and min(x) >= 0 and max(x) <= cap, k, x)
    require(sum(x) == k and sum(t*a for t, a in enumerate(x)) == k*(k-1), k, x)
    ordinary, folded = hinges(k, x)
    require(min(ordinary) >= 0, k, x, ordinary)
    if k >= 4:
        require(min(folded) >= 0, k, x, folded)
    if strict:
        require(min(x) > 0 and max(x) < cap and min(ordinary) > 0, k, x)
        if k >= 4:
            require(min(folded) > 0, k, x)
    defect = sum(x[:2]) + sum(x[:4]) - 4
    u = [int(i == 1) + max(0, i-2) for i in range(k)]
    v = [int(t in (1, 3)) + max(0, t-4) for t in range(2*k-1)]
    require(all(v[i+j] <= a+b for i, a in enumerate(u) for j, b in enumerate(u)), k)
    require(sum(a*b for a, b in zip(x, v)) - 2*sum(u) == 2*defect, k, x)
    return defect


def examples():
    sharp = full = strict = 0
    for k in range(3, 17):
        for cap in map(F, ("1", "101/100", "5/4", "3/2", "2", "5")):
            e = min(cap-1, F(1, 2))
            x = [F(0), 1+e, 1-2*e, 1+e, F(0)] + [F(0), F(1)]*(k-3)
            require(check(k, x, cap) == e, k, cap)
            if k == 3:
                require(hinges(k, x)[1] == [-e], k, x)
            sharp += 1
            if cap < F(3, 2):
                s = min((3-2*cap)/4, F(1, 32*k))
                y = x.copy()
                y[0], y[2], y[4] = s, y[2]-2*s, s
                h = s / (4*k)
                for i in range(2, k-1):
                    y[2*i] -= h
                    y[2*i+1] += 2*h
                    y[2*i+2] -= h
                require(min(y) > 0 and check(k, y, cap) == e, k, y)
                full += 1
            if e > 0:
                independent = [F(min(t+1, 2*k-1-t), k) for t in range(2*k-1)]
                base = check(k, independent, cap)
                require(base == (F(-1, 3) if k == 3 else F(13, k)-4), k, base)
                alpha = e / (2*(e-base))
                z = [(1-alpha)*a+alpha*b for a, b in zip(x, independent)]
                require(check(k, z, cap, strict=True) == e/2, k, z)
                strict += 1
    print(f"Atoms: {sharp} sharp, {full} full-support sharp, {strict} strict mixtures.",
          flush=True)


def supplement():
    # The nine-cell example and a tight permutation, in count units.
    x = [F(i, 200) for i in (99, 202, 5, 188, 0, 202, 0, 202, 0, 202, 0, 202,
                              0, 202, 0, 202, 94)]
    check(9, x, F(101, 100))
    u = (0, -3, -6, -1, -4, 1, -2, 3, 0)
    v = [min(u[i]+u[t-i] for i in range(9) if 0 <= t-i < 9) for t in range(17)]
    p = (0, 1, 3, 4, 5, 6, 7, 8, 2)
    require(sorted(p) == list(range(9)), p)
    sums = [i+j for i, j in enumerate(p)]
    require(len(set(sums)) == 9 and sum(v[t] for t in sums) == 2*sum(u), sums)
    require(sum(a*b for a, b in zip(x, v))-2*sum(u) == F(6, 25), v)
    print("Nine-cell interpolation: cap, both orders, strict defect and tight permutation verified.",
          flush=True)


if __name__ == "__main__":
    examples()
    supplement()
    for script in ("grid_check.py", "grid_six.py", "library_check.py"):
        run([sys.executable, "-IBO" if sys.flags.optimize else "-IB",
             str(Path(__file__).with_name(script))], check=True)
