"""Finite checks for the endomorphism criteria. Python 3.10+, standard library."""
from collections import defaultdict
from itertools import product


def require(cond, *details):
    if not cond:
        raise ValueError(details)


def product_map(f, g):
    return tuple(g[y] for y in f)


def xor_closure(points):
    base = next(iter(points))
    span = {0}
    for p in points:
        d = base ^ p
        span |= {x ^ d for x in span}
    return {base ^ x for x in span}


def check_model(name, n, constants=(), cycle=(), geometry="", translation=None):
    # In action models 'cycle' is a permutation generating the action.
    # In vector models elements are two-bit vectors, addition is XOR.
    X = tuple(range(n))
    require(not geometry or n == 4)
    C = frozenset(constants)
    perm = cycle or X
    require(set(perm) == set(X) and {perm[x] for x in C} == C)

    def maps(U, W):
        # Generate the homomorphisms U -> W directly on the smaller domain.
        free = sorted(set(U) - C)
        for values in product(W, repeat=len(free)):
            f = dict(zip(free, values))
            f.update((x, x) for x in C)
            if any(f[perm[x]] != perm[f[x]] for x in U):
                continue
            if geometry:
                z = min(U)
                if any(f[x ^ y ^ z] != f[x] ^ f[y] ^ f[z] for x in U for y in U):
                    continue
                if translation is not None and any(
                        f[x ^ translation] != f[x] ^ translation for x in U):
                    continue
            yield f

    S = [tuple(f[i] for i in X) for f in maps(X, X)]
    ids = {f: i for i, f in enumerate(S)}
    unit = ids[X]
    T = range(len(S))
    mul = [[ids[product_map(f, g)] for g in S] for f in S]
    zero = [a for a in T if all(mul[a][b] == a == mul[b][a] for b in T)]
    require(len(zero) == (len(C) == 1), name, "zero", zero)
    z = zero[0] if zero else None
    pointed = next(iter(C)) if zero else None
    powers = [[unit for _ in T]]
    for _ in range(max(3, n)):
        powers.append([mul[powers[-1][a]][a] for a in T])

    # Direct finite semigroup calculations.
    factors = defaultdict(list)
    direct = set()
    for g, h in product(T, repeat=2):
        a, b = mul[g][h], mul[h][g]
        factors[a, b].append((g, h))
        direct.add((a, b, g, h))
    reach = [{b for b in T if (a, b) in factors} for a in T]
    for mid in T:
        for row in reach:
            if mid in row:
                row.update(reach[mid])
    images = [frozenset(f) for f in S]
    star = []
    for a in T:
        p = unit
        for _ in range(n):
            p = mul[p][a]
        while mul[p][p] != p:
            p = mul[p][a]
        star.append(p)

    ok = [[not zero or a == z or all(mul[t][g] != z
            for t in (mul[u][a] for u in T) if t != z) for g in T] for a in T]
    opposite = [[not zero or a == z or all(mul[g][t] != z
            for t in (mul[a][u] for u in T) if t != z) for g in T] for a in T]
    cache = {}

    def homs(U, W):
        if (U, W) not in cache:
            cache[U, W] = [(f, len(set(f.values())) == len(U),
                            set(f.values()) == W,
                            not zero or all(x == pointed or f[x] != pointed for x in U))
                           for f in maps(U, W)]
        return cache[U, W]

    def system(a, b, U, W):
        return [(injective, onto, reflects) for f, injective, onto, reflects in homs(U, W)
                if all(f[S[a][x]] == S[b][f[x]] for x in U)]

    def isomorphic(a, b, U, W):
        return len(U) == len(W) and any(i and s for i, s, _ in system(a, b, U, W))

    inter = {(a, b): [g for g in T if mul[a][g] == mul[g][b]]
             for a, b in product(T, repeat=2)}
    for a, b in product(T, repeat=2):
        forward, back = inter[a, b], inter[b, a]
        U, W = images[a], images[b]
        fs = system(a, b, U, W)
        require(bool(fs) == bool(forward), name, a, b, "left")
        if z is None or z not in (a, b):
            require(any(r for _, _, r in fs) == any(ok[a][g] for g in forward),
                    name, a, b, "reflect")
            require(any(s or not zero for _, s, _ in fs) ==
                    any(opposite[b][g] for g in forward), name, a, b, "opposite")
        else:
            require((a == b) == (any(r for _, _, r in fs) and
                    any(r for _, _, r in system(b, a, W, U))), name, a, b, "zero class")
        natural = any(mul[a][mul[g][h]] == a and mul[b][mul[h][g]] == b
                      for g in forward for h in back)
        require(natural == isomorphic(a, b, U, W), name, a, b, "natural")
        trace = any(mul[g][h] == star[a] and mul[h][g] == star[b]
                    for g in forward for h in back)
        require(trace == (b in reach[a]) == isomorphic(a, b, images[star[a]], images[star[b]]),
                name, a, b, "stable")

    # Compare every prescribed lag to actual ladder composites, without
    # identifying different witnesses having the same two endpoints.
    steps = defaultdict(list)
    for a, b, g, h in direct:
        steps[a].append((b, g, h))
    ladders = direct
    count = rejected = 0
    for m in (1, 2, 3):
        if m > 1:
            ladders = {(a, d, mul[g][u], mul[v][h])
                       for a, b, g, h in ladders for d, u, v in steps[b]}
        predicted = set()
        for a, b in product(T, repeat=2):
            for g, h in factors.get((powers[m][a], powers[m][b]), ()):
                if mul[a][g] != mul[g][b] or mul[b][h] != mul[h][a]:
                    continue
                count += 1
                sizes = []
                for i in range(m + 1):
                    pairs = set(zip(S[powers[i][a]], S[g])) | set(zip(S[h], S[powers[m-i][b]]))
                    if geometry:
                        size = len(xor_closure({x*n+y for x, y in pairs}))
                    else:
                        require(all(x == y or x not in C or y not in C for x, y in pairs),
                                name, m, "diagonal")
                        size = len(pairs)
                    sizes.append(size)
                if geometry:
                    # A convex dimension sequence means log-convex cardinalities.
                    require(all(sizes[i] ** 2 <= sizes[i-1]*sizes[i+1] for i in range(1, m)),
                            name, m, a, b, g, h, sizes)
                if max(sizes) <= n:
                    predicted.add((a, b, g, h))
                else:
                    rejected += 1
        require(predicted == ladders, name, m, "ladder", next(iter(predicted ^ ladders), None))
    print(f"{name}: {len(S)} maps, {len(S)**2} ordered pairs, {count} witnesses, "
          f"{rejected} prescribed ladders obstructed")


def main():
    check_model("sets", 3)
    check_model("pointed", 4, (0,))
    check_model("two constants", 4, (0, 1))
    check_model("involution with two moving constants", 6, (0, 1), (1, 0, 3, 2, 5, 4))
    check_model("binary plane", 4, (0,), geometry="linear")
    check_model("binary plane fixing a line", 4, (0, 1), geometry="linear")
    check_model("binary affine plane", 4, geometry="affine")
    check_model("binary affine plane with translation", 4, geometry="affine", translation=1)


if __name__ == "__main__":
    main()
