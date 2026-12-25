"""Check the graph estimate and the charged branching inequality exactly.

Each vector of edge multiplicities specifies one loopless multigraph. The
matching recurrence counts differently labelled parallel edges separately.
All tests use integers. The displayed branch bounds round upwards.
"""
from functools import lru_cache
from itertools import product
from math import isqrt

SCALE = 1 << 80


def check_true(condition, detail):
    if not condition:
        raise ValueError(detail)


@lru_cache(None)
def branch_upper(w, q):
    # r = 3^q * 2^(-(w+6q)/4). Two integer square roots give floor(SCALE*r).
    return 1 + isqrt(isqrt((SCALE**4 * 3**(4*q)) >> (w+6*q)))


def check(n, cap):
    pairs = [(i, j) for i in range(n) for j in range(i + 1, n)]
    count = 0
    worst_raw = worst_charged = 0
    for weights in product(range(cap + 1), repeat=len(pairs)):
        adj = [[0] * n for _ in range(n)]
        for (i, j), a in zip(pairs, weights):
            adj[i][j] = adj[j][i] = a

        @lru_cache(None)
        def data(mask):
            vertices = [i for i in range(n) if mask >> i & 1]
            e = sum(adj[i][j] for i in vertices for j in vertices if i < j)
            B = len(vertices) + 2 * e
            unseen = set(vertices)
            b = q = 0
            components = 0
            while unseen:
                stack = [unseen.pop()]
                component = []
                while stack:
                    x = stack.pop()
                    component.append(x)
                    for y in list(unseen):
                        if adj[x][y]:
                            unseen.remove(y)
                            stack.append(y)
                components += 1
                ce = sum(adj[i][j] for i in component for j in component if i < j)
                if len(component) == 2 and ce in (1, 2, 3):
                    q += ce == 2
                else:
                    b += len(component) + 2 * ce
            return B, b, q, e, components

        @lru_cache(None)
        def Z(mask):
            if not mask:
                return 1
            x = (mask & -mask).bit_length() - 1
            rest = mask ^ (1 << x)
            return Z(rest) + sum(adj[x][y] * Z(rest ^ (1 << y))
                                 for y in range(n) if rest >> y & 1 and adj[x][y])

        full = (1 << n) - 1
        B, b, q, e, components = data(full)
        # Fourth powers. For 0 <= x <= 1, convexity gives 2^x <= 1+x.
        check_true(0 <= b <= 5000, (b, weights))
        lhs = Z(full)**4 * (5000 + b) * 2**(6*q)
        rhs = 5000 * 2**B * 3**(4*q)
        check_true(lhs <= rhs, (n, weights, Z(full), B, b, q))
        if components == 1 and n >= 3:
            deg = [sum(adj[i]) for i in range(n)]
            x = min(range(n), key=lambda i: deg[i])
            branches = [full ^ (1 << x)]
            for y in range(n):
                branches.extend([full ^ (1 << x) ^ (1 << y)] * adj[x][y])
            raw = charged = 0
            for mask in branches:
                BB, bb, qq, ee, _ = data(mask)
                w, L, h = B - BB, b - bb, e - ee
                check_true(qq <= h and 0 <= L <= 5*w and L <= 20000, (n, weights))
                r = branch_upper(w, qq)
                raw += r
                charged += r * (20000 + L)
            check_true(100*raw <= 99*SCALE, (n, weights, raw))
            check_true(charged < 20000*SCALE, (n, weights, charged))
            worst_raw = max(raw, worst_raw)
            worst_charged = max(charged, worst_charged)
        count += 1
    print(n, cap, count, ceiling_ppm(worst_raw, SCALE),
          ceiling_ppm(worst_charged, 20000*SCALE))
    return count


def ceiling_ppm(num, denom):
    return (10**6*num + denom - 1) // denom


def main():
    check_true(9 * 99**249 < 100**249, "interpolation")
    check_true(3**8 < 2**13, "Gamma")
    check_true(3**32 < 2**51, "omitted incidence")
    check_true(3**3 < 2**5, "pruning")
    print("vertices cap graphs upper-raw-ppm upper-charged-ppm")
    ranges = [(0, 0), (1, 0), (2, 12), (3, 6), (4, 4), (5, 2), (6, 1)]
    total = sum(check(n, cap) for n, cap in ranges)
    check_true(total == 107800, total)
    print("Graphs checked:", total)


if __name__ == "__main__":
    main()
