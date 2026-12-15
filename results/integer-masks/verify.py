"""Small exact window LPs, path kernels and tied-mode checks. Python 3.9+."""
from fractions import Fraction as Q
from itertools import product
from math import prod


def check(b):
    if not b:
        raise ArithmeticError("inconsistent certificate")


def value(p, q):
    ys = {x+j for x in p for j in q}
    return sum(max(a*q.get(y-x, 0) for x, a in p.items()) for y in ys)


def simplex(rows, b, c):
    # Max c.x with x>=0, A x<=b and b>=0. Bland's rule, explicit slacks.
    n, m = len(c), len(b)
    basis = [n+i for i in range(m)]
    tab = [[Q(t) for t in row + [int(i == j) for j in range(m)] + [b[i]]]
           for i, row in enumerate(rows)]
    tab.append([Q(-z) for z in c]+[Q(0)]*(m+1))
    check(min(b) >= 0)
    while True:
        a = next((j for j in range(n+m) if tab[-1][j] < 0), None)
        if a is None:
            break
        i = min((i for i in range(m) if tab[i][a] > 0),
                key=lambda i: (tab[i][-1]/tab[i][a], basis[i]))
        u = [v/tab[i][a] for v in tab[i]]
        for k, row in enumerate(tab):
            if k != i and row[a]:
                tab[k] = [s-row[a]*t for s, t in zip(row, u)]
        tab[i], basis[i] = u, a
    x = [Q(0)]*(n+m)
    for i, k in enumerate(basis):
        x[k] = tab[i][-1]
    x, d = x[:n], tab[-1][n:n+m]
    dot = lambda a, z: sum(p*q for p, q in zip(a, z))
    # Verify both sides against the original constraints.
    check(min(x+d) >= 0 and all(dot(row, x) <= bi for row, bi in zip(rows, b)))
    check(all(dot(col, d) >= cj for col, cj in zip(zip(*rows), c)))
    check(dot(x, c) == dot(d, b) == tab[-1][-1])
    return dot(x, c), x


def window(p, n, B, relax=False):
    # q0 = 1 - sum(other masses) - missing.
    # Write output variable y_s as p_s - u_s, splitting u_s into two signs.
    sites = [i for i in range(-n, n+1) if i]
    all_sites = sites+[0]
    k = len(sites)+int(relax)
    outputs = sorted({j+x for j in all_sites for x in p})
    h = len(outputs)
    z = [0]*(2*h)
    rows = [[1]*k+z, list(map(abs, sites))+[0]*int(relax)+z]
    b = [1, B]
    if relax:
        rows.append([0]*(k-1)+[n+1]+z)
        b.append(B)
    for i, s in enumerate(outputs):
        term = z.copy()
        term[i], term[h+i] = 1, -1
        for x, a in p.items():
            j = s-x
            if j == 0:
                rows.append([-a]*k+term)
                b.append(0)
            elif j in sites:
                u = [0]*k
                u[sites.index(j)] = a
                rows.append(u+term)
                b.append(p.get(s, 0))
    gain, x = simplex(rows, b, [0]*k+[1]*h+[-1]*h)
    q = dict(zip(sites, x))
    q[0] = 1-sum(x[:k])
    check(min(q.values()) >= 0 and sum(abs(j)*v for j, v in q.items()) <= B)
    check(1-sum(q.values()) == (x[k-1] if relax else 0))
    check(value(p, q) == 1-gain)
    return 1-gain


def lp_cases():
    for weights in ((4, 3, 2), (2, 5, 3), (3, 1, 3), (1, 1, 1, 1)):
        p = {i: Q(w, sum(weights)) for i, w in enumerate(weights)}
        B = Q(1, 16)
        L = window(p, 1, B, True)
        v = {0: Q(1, 2), 1: Q(1, 2)}
        G = L-value(p, v)
        check(G > 0)
        N = max(1, Q(1, 2)//G)
        check((N+1)*G > Q(1, 2))
        F = [window(p, N, B*i/4) for i in range(5)]
        check(F == [window(p, N+2, B*i/4) for i in range(5)])
        print("weights, budget, lower, N, value", weights, B, L, N, F[-1])


def paths(r):
    D = max(map(abs, r))
    a = next(i for i in r if i > 0 and
             all(r[i]**j >= r[j]**i for j in r if j > 0))
    # Compare bounded-length relaxation with the exceptional-step formula.
    K = {0: Q(1)}
    for _ in range(20+2*D**3):
        nxt = K.copy()
        for j, v in K.items():
            for x, w in r.items():
                nxt[j+x] = max(nxt.get(j+x, 0), w*v)
        K = nxt
    for j in range(D*D, 21):
        candidates = [Q(0)]
        for b in range(a):
            for extra in product(set(r)-{a}, repeat=b):
                m, rem = divmod(j-sum(extra), a)
                if rem == 0:
                    candidates.append(prod((r[x] for x in extra), start=Q(1))*r[a]**m)
        check(K.get(j, 0) == max(candidates))
    return 21-D*D


def tied():
    p = {-3: Q(1, 9), 0: Q(1, 3), 1: Q(2, 9), 4: Q(1, 3)}
    # Evaluate the exact infinite plateau via the two tail sums.
    beta = Q(15, 16)
    for l in (4, 11, 32, 120):
        w = lambda j: beta**max(0, abs(j)-l)
        Z = 2*l+1+2*beta/(1-beta)
        def f(j):
            return max(v*w(j-i) for i, v in p.items())
        lo, hi = -l-4, l+5
        total = sum(f(j) for j in range(lo+1, hi))+(f(lo)+f(hi))/(1-beta)
        check(total == (Z+4)/3)


if __name__ == "__main__":
    lp_cases()
    count = 0
    for d in (1, 2, 3):
        for left, right, far in product((1, 2, 3), repeat=3):
            count += paths({-d: Q(left, 5), 1: Q(right, 5), d+1: Q(far, 5)})
    print("kernel comparisons", count)
    tied()
    print("four tied-mode infinite plateaus checked")
