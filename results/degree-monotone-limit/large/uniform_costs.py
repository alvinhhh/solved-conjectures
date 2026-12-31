"""Exact checks of the uniform discharging estimates and weighted tree centers."""
from itertools import product
from math import gcd


def check(ok, *where):
    if not ok:
        raise ArithmeticError(where)


# Units are 1/480. Both endpoints suffice for inequalities affine in 1/X.
def paths(z):
    a = 720+7*z
    L = 9120-13*z
    J = 5856-33*z//2

    def price(g, h, row=False):
        if h > 1:
            return {q-1: -7200, q-2: -1200}.get(g, 0 if g >= 5 else 2880)
        return {q-1: -528 if row else -a, q-2: -384}.get(g, 3792)

    ordinary = rows = 0
    for q in range(13, 69):
        for m in range(1, q):
            for l, r in product(range(2), repeat=2):
                if (m == 1 and l+r) or (m == 2 and l+r == 2) or (m == q-1 and l+r):
                    continue
                balance = m*a-(l+r)*J
                for i in range(1, m+1):
                    g = max(i+l, m+1-i+r)
                    h = 3-(i > 1)-(i < m)-l*(i == 1)-r*(i == m)
                    check(1 <= g < q and 1 <= h <= 3, "profile", q, m, i)
                    p = price(g, h)
                    check(p <= 3792 and (g < q-2 or p <= -384), "cap")
                    if h >= 2:
                        check(p <= 2880 and (g < 5 or p <= 0), "multiple highs")
                    balance += h*p
                check(balance > 0, "path", q, m, l, r, balance)
                ordinary += 1
        m = q-3
        bills = [price(max(i+2, m+3-i), 1, True) for i in range(1, m+1)]
        check(m*a+sum(bills) > 2*L and bills.count(-528) == 2, "row", q)
        rows += 1
    print("480/X", z, "ordinary profiles", ordinary, "rows", rows)


def accounts(z):
    A, W, B, a, L = 10560+z, 14640, 5808, 720+7*z, 9120-13*z
    H, C, P = W-A, L-a, (B+a)//2
    J, E, U = L-P, C-P, 2*C-B
    S, F = 2*C-A, 3*C-A
    check(2*P == B+a and 2*P < L < 2*J and L-2*P == C-B, "isolated low")
    check(2*J-a <= U and P <= 3300 and E <= 5136 and J <= 5856, "inputs")
    check(A+7008 >= 3*J+z and 2*B-384 < W, "increase")
    check(4*J-5*H == 3024-61*z and 3*5856 < 5*H, "degree five")
    for j in range(2, 6):
        check(7008*(5-j)+3024*(j-1) <= 24048 < 6*H, "shortfall", j)
    check(30240-11*z > 5*5856 and 9840-6*z > 5856, "degree six")
    check(3*B-7200 < A and 2*B-1056 <= A and 2*B-a-384 < A, "isolated")
    check(2*B-1200 < A and B-768 < A, "pair")
    check(F == W-61*z and S == 6240-41*z and A-C == 2160+21*z, "peaks")
    check(4*B+2*3792 < 3*A and B+3792 < A, "cycle")
    check(W-U+A-E > 6240 and W-5856 > 6240, "branch")
    check(3*C+5856 < 3*A and 4*C-3*A == 1920-83*z, "diamond")
    check(S-(A-C) <= 4080 and 6240+2*4080 < W and 6240+4080 < A, "payments")
    check(W-2*S >= 2160 and W-B > max(3*B-A, 2*(2*B-A)), "terminal")
    check(W+A-3*5856 >= 7632 and W-U >= 3648 and 9*3648 > 2*W, "deep")
    check(4*(W+A-3*B) > 2*W and W > 2*(3*B-A), "shallow")
    check(3*(2*B+3792-A) < W and W+384-B > 3*B-A, "tiny")
    check(3*P > 9760 and W-3792-61*z > 9760 and 16800-8*61*z > 9760, "gap")
    check(W-3300 > 9760 and W-U > 61*z, "child")
    print("480/X", z, "bill inequalities passed")


def leaves(d):
    return 2**(d//2+1) if d % 2 else 3*2**(d//2-1)


def sizes():
    for d in range(10, 257):
        x, y = leaves(d), leaves(d-1)
        a, b = 60*x-25, 41*x-12
        check(60*b-41*a == 305 and b//gcd(a, b) >= 69, "denominator", d)
        check(3*y == 2*x if d % 2 == 0 else 4*y == 3*x, "leaf ratio", d)
        for e in (d-1, d):
            slots = 4 if e % 2 else 3
            cap = 2**(e//2-1)
            check(slots*cap == leaves(e), "central group", e)
            check(x >= 2*(x-leaves(e)+cap), "gap slot", d, e)
        for u in range(2, 12):
            if u*(x-2) % 5:
                continue
            counts = (3*x*u, 3*x*u, (2*x-2)*u, u*(x-2)//5)
            check(5*sum(counts) == u*b, "order", d, u)
            check(5*sum(i*n for i, n in enumerate(counts, 2)) == 2*u*a, "size", d, u)
    print("diameters 10 through 256 passed")


def centers():
    checked = 0
    for n in range(1, 6):
        for ps in product(*(range(i) for i in range(1, n))):
            ds = [[0]*n for _ in range(n)]
            for i, p in enumerate(ps, 1):
                for j in range(i):
                    ds[j][i] = ds[i][j] = ds[p][j]+1
            # Distances are doubled to include edge midpoints.
            points = [tuple(2*x for x in r) for r in ds]
            points.extend(tuple(1+2*min(a, b) for a, b in zip(ds[i], ds[p]))
                          for i, p in enumerate(ps, 1))
            for ts in product((0, 2, 4, 6), repeat=n):
                f = [max(t+x for t, x in zip(ts, pt)) for pt in points]
                m = min(f)
                pt = points[f.index(m)]
                check(f.count(m) == 1 and all(f[i] == m+pt[i] for i in range(n)),
                      "radius", ps, ts, f)
                checked += 1
    print("weighted trees checked", checked)


if __name__ == "__main__":
    for z in (0, 10):
        paths(z)
        accounts(z)
    sizes()
    centers()
