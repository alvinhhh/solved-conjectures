#!/usr/bin/env python3
"""Finite checks of labeled completions and the denominator restrictions."""

from itertools import combinations, permutations, product
from math import factorial, gcd, lcm


def require(b, message):
    if not b:
        raise ValueError(message)


def order(perm):
    """Compute the order from the cycles, without a presentation matrix."""
    seen = set()
    period = 1
    for v in range(len(perm)):
        if v not in seen:
            length = 0
            while v not in seen:
                seen.add(v)
                v = perm[v]
                length += 1
            period = lcm(length, period)
    return period


def reachable(moves, x):
    seen, queue = {x}, [x]
    for a in queue:
        for move in moves:
            y = move[a]
            if y not in seen:
                seen.add(y)
                queue.append(y)
    return seen


def enumerate_wraps(labels):
    """Try every permutation, with no restriction on how it acts on orbits."""
    n = len(labels[0])
    connected = cyclic = 0
    for c in permutations(range(n)):
        if any(g[c[x]] != c[g[x]] for g in labels for x in range(n)):
            continue
        moves = [tuple(n + g[x] for x in range(n)) +
                 tuple(2*n + g[x] for x in range(n)) +
                 tuple(g[c[x]] for x in range(n)) for g in labels]
        if len(reachable(moves, 0)) != 3*n:
            continue
        require(all(len({g[x] for g in moves}) == len(labels) for x in range(3*n)),
                "repeated image")
        require(all(f[g[x]] == g[f[x]] for g, f in combinations(moves, 2)
                    for x in range(3*n)), "noncommuting moves")
        connected += 1
        # The action is regular and abelian. The exponent is the lcm
        # of the generator orders. It equals the group order iff cyclic.
        cyclic += lcm(*map(order, moves)) == 3*n
    return connected, cyclic


def group(moduli):
    pts = list(product(*(range(q) for q in moduli)))
    index = {x: i for i, x in enumerate(pts)}
    addition = [[index[tuple((a+b) % q for a, b, q in zip(x, y, moduli))]
                 for y in pts] for x in pts]
    return pts, addition


def check_wraps():
    cases = ever = connected = cyclic = 0
    for moduli in [(i,) for i in range(1, 9)] + [(2, 2), (2, 4), (2, 2, 2)]:
        pts, add = group(moduli)
        h = len(pts)
        generators = [x for x, a in enumerate(pts) if sum(a) <= 1]
        for t in range(1, 8 // h + 1):
            labels = [tuple(h*i + add[u][x] for i in range(t) for x in range(h))
                      for u in generators]
            m, c = enumerate_wraps(labels)
            count = factorial(t-1) * h**t
            g = gcd(h, 3*t)
            phi = sum(gcd(x, g) == 1 for x in range(g))
            pred = count*phi//g if lcm(*moduli) == h else 0
            require((m, c) == (count, pred), ("count", moduli, t, m, c))
            cases += 1
            ever += factorial(t*h)
            connected += m
            cyclic += c
    # Commuting, pointwise distinct, transitive on each of two orbits,
    # but the stabilizers differ. A connected extension is impossible.
    labels = [tuple(4*i + (j+shift[i]) % 4 for i in range(2) for j in range(4))
              for shift in [(0, 0), (1, 1), (2, 3)]]
    require(enumerate_wraps(labels) == (0, 0), "nonfree action")
    print("PASS", cases, "free actions and one nonfree action,", ever + factorial(8),
          "possible wraps,", connected, "connected,", cyclic, "cyclic")


def factors(b):
    p = 2
    while b > 1:
        power = 1
        while b % p == 0:
            power *= p
            b //= p
        if power > 1:
            yield p, power
        p += 1


def balanced_projection(pts, moduli, steps, r, p):
    """Search onto cyclic p-groups directly, starting at order p."""
    q = p
    while any(n % q == 0 for n in moduli):
        coeffs = (range(0, q, q//gcd(q, n)) for n in moduli)
        for coef in product(*coeffs):
            if all(a % p == 0 for a in coef):
                continue
            row = [r] + [0]*(q-1)
            for i in steps:
                row[sum(a*b for a, b in zip(coef, pts[i])) % q] += 1
            if all(row[j] == row[j % (q//p)] for j in range(q)):
                return q
        q *= p
    return None


def check_host(moduli):
    pts, add = group(moduli)
    n = len(pts)
    inverse = [a.index(0) for a in add]
    pairs = [set((i, j)) for i, j in enumerate(inverse) if 0 < i <= j]
    seen = tested = strict = split = 0
    for mask in range(1, 2**len(pairs)):
        steps = set().union(*(p for i, p in enumerate(pairs) if mask >> i & 1))
        d = len(steps)
        if len(reachable([add[i] for i in steps], 0)) != n:
            continue
        adj = [{row[i] for i in steps} for row in add]
        for r in range(1, d//2 + 1):
            m = d+r
            if r*n % m:
                continue
            # Translation puts a hole at zero.
            candidates = sorted(set(range(1, n)) - adj[0])
            for others in combinations(candidates, r*n//m - 1):
                holes = {0, *others}
                if any(len(row & holes) != (0 if i in holes else r)
                       for i, row in enumerate(adj)):
                    continue
                seen += 1
                b = m//gcd(m, r)
                for p, pe in factors(b):
                    q = balanced_projection(pts, moduli, steps, r, p)
                    require(q and p*r <= m, ("missing projection", moduli, steps, r, p))
                    if m < p*(r+2):
                        require(q == p, "small excess")
                    if sum(x % p == 0 for x in moduli) == 1:
                        require(pe*r <= m, "cyclic primary")
                        if p*r < m < 2*p*r:
                            axis = next(i for i, v in enumerate(moduli) if v % p == 0)
                            z = p
                            while moduli[axis] % z == 0:
                                row = [0] * z
                                for h in holes:
                                    row[pts[h][axis] % z] += 1
                                if any(row[i] != row[i % (z//p)] for i in range(z)):
                                    require(any(pts[s][axis] % z == 0 for s in steps),
                                            "missing genuine zero")
                                z *= p
                    tested += 1
                unseen = set(range(n)) - holes
                sizes = []
                while unseen:
                    dist = [unseen.pop()]
                    for x in dist:
                        for y in adj[x] & unseen:
                            unseen.remove(y)
                            dist.append(y)
                    sizes.append(len(dist))
                if d > 2*r:
                    require(len(sizes) == 1, "disconnected below endpoint")
                    strict += 1
                else:
                    require(len(set(sizes)) == 1, "unequal component sizes")
                    require(all(add[x][y] in holes for x in holes for y in holes),
                            "holes fail subgroup test")
                    split += len(sizes) > 1
    return seen, tested, strict, split


def check_sharpness():
    cases = 0
    vertices = 0
    for p, r in product((2, 3, 5, 7, 11), (1, 2)):
        if (p, r) in ((2, 2), (3, 1)):
            continue
        q = r+2
        R = set(range(0, q, q//r))
        for j in range(2, 10):
            N = p**j
            if N*q > 3000:
                break
            M = N//p
            S = {(a*M, u) for a in range(1, p) for u in R}
            forward = {(1+a*M, 1) for a in range(p)}
            S.update(forward)
            S.update(((-x) % N, (-u) % q) for x, u in forward)
            W = set(product(range(M), R))
            require(len(S)+r == p*q and (1, 1) in S and gcd(q, N) == 1, "host")
            for x, u in product(range(N), range(q)):
                hits = sum(((x+y) % N, (u+v) % q) in W for y, v in S)
                require(hits == (0 if (x, u) in W else r), ("cover", p, j))
            for level in range(1, j+1):
                z = p**level
                row = [r]+[0]*(z-1)
                for x, _ in S:
                    row[x % z] += 1
                equal = all(row[i] == row[i % (z//p)] for i in range(z))
                require(equal == (level == j), ("first balanced quotient", p, j, level))
            cases += 1
            vertices += N*q
    print("PASS", cases, "sharp examples,", vertices, "vertex equations")


def main():
    check_wraps()
    check_sharpness()
    moduli = [(i,) for i in range(2, 13)] + [(2, 2), (2, 4), (2, 2, 2), (3, 3), (2, 6)]
    records = [check_host(m) for m in moduli]
    seen, tested, strict, split = map(sum, zip(*records))
    require(seen > 0 and split > 0 and strict > 0 and tested >= seen, "coverage")
    print("PASS", len(records), "abelian groups,", seen, "normalized omitted sets,",
          tested, "prime checks,", strict, "strict,", split, "disconnected")
    k, d = 4, 7
    r, m = d-k, 2*d-k
    require(m//gcd(m, r) % 5 == 0 and 5*r > m, "quartic exclusion")


if __name__ == "__main__":
    main()
