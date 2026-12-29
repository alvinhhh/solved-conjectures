"""Compare the subgroup formula with exact covers grouped by full periods.

All subgroups in a series are stored as actual sets of elements. Different
subgroups of the same order must remain distinguishable.
"""
from collections import Counter
from itertools import product
from math import prod


def require(condition, message):
    if not condition:
        raise ArithmeticError(message)


def make_group(p, a, moduli):
    """Index a group element by its primary component times n plus its label."""
    words = list(product(*(range(m) for m in moduli)))
    n = len(words)
    index = {w: j for j, w in enumerate(words)}
    Q = frozenset(range(n))
    P = p**a
    labels = [[index[tuple((x+y) % m for x, y, m in zip(u, v, moduli))]
               for v in words] for u in words]
    neg = [next(t for t in Q if labels[t][x] == 0) for x in Q]

    def add(x, y):
        return ((x//n + y//n) % P)*n + labels[x % n][y % n]

    def inverse(x):
        return ((-(x//n)) % P)*n + neg[x % n]

    def subgroup(b, D):
        return frozenset(i*n + y for i in range(0, P, p**b) for y in D)

    subs = []
    for mask in range(1, 1 << n, 2):
        D = frozenset(y for y in Q if mask >> y & 1)
        if all(labels[u][v] in D for u in D for v in D):
            subs.append(D)
    return add, inverse, subgroup, sorted(subs, key=len)


def direct(A, N, add, inverse):
    """Enumerate each partition by translates of -A with 0 a center."""
    masks = [sum(1 << add(c, inverse(x)) for x in A) for c in range(N)]
    options = [[] for _ in range(N)]
    for c in range(N):
        for x in A:
            options[add(c, inverse(x))].append(c)

    def search(free, centers):
        if not free:
            yield frozenset(centers)
            return
        lowest = (free & -free).bit_length()-1
        for c in options[lowest]:
            if masks[c] & free == masks[c]:
                yield from search(free ^ masks[c], centers + [c])

    yield from search(((1 << N)-1) ^ masks[0], [0])


def periods(X, H, add):
    """Full preimage of the periods of X modulo H, with 0 in X."""
    full = frozenset(add(x, h) for x in X for h in H)
    return frozenset(t for t in full if all(add(x, t) in full for x in X))


def alternating(A, B, N, add):
    chain = [periods(A, {0}, add)]
    while len(chain[-1]) < N:
        for tile in (B, A):
            new = periods(tile, chain[-1], add)
            require(chain[-1] < new, "nonincreasing period step")
            chain.append(new)
    return tuple(chain)


def primitive(c, kappa, D, E, subs):
    """Subgroups between D and E represent the subgroup lattice of E/D."""
    mu = {}
    result = 0
    for X in subs:
        if D <= X <= E:
            mu[X] = 1 if D == X else -sum(v for Y, v in mu.items() if Y < X)
            size = len(X)//len(D)
            require(kappa % size == 0, "fractional orbit count")
            result += mu[X]*c**(kappa//size-1)
    require(result > 0, "empty predicted period class")
    return result


def predicted(A, p, a, n, add, inverse, subgroup, subs):
    """Use active digit positions, nested subgroups and Möbius inversion."""
    N = (p**a)*n
    m = N//len(A)
    differences = {add(x, inverse(y)) for x in A for y in A}
    positions = [i for i in range(a)
                 if any((d//n) % p**i == 0 and (d//n) % p**(i+1) != 0
                        for d in differences)]
    ell = len(positions)
    require(len({x//n for x in A}) == len(A) == p**ell and 0 in positions,
            "bad primary projection")
    gaps = [i-r for r, i in enumerate(positions)] + [a-ell]
    jumps = [{d % n for d in differences if (d//n) % p**i == 0}
             for i in positions] + [{0}]
    result = {}

    def build(seq):
        r = len(seq)
        if r < ell+1:
            for D in subs:
                if r == ell and D != {0}:
                    continue
                if not jumps[r] <= D:
                    continue
                if r and not D <= seq[-1]:
                    continue
                if r and gaps[r] == gaps[r-1] and D != seq[-1] and jumps[r-1] <= D:
                    continue
                build(seq + [D])
            return
        F = [p**g*(n//len(D)) for g, D in zip(gaps, seq)]
        require(F[0] == 1 and F[-1] == m, "generation or endpoint")
        cuts = [0] + [i for i in range(1, ell+1) if F[i] != F[i-1]]
        s = cuts[-1]
        count = p**((ell-s)*(m-1))
        chain = [subgroup(a-(ell-s), {0})]
        for u, w in reversed(list(zip(cuts, cuts[1:]))):
            D = seq[u]
            chain.extend((subgroup(positions[w-1]+1, D), subgroup(positions[u], D)))
            E = seq[u-1] if u else D
            count *= primitive(p**(w-u), F[u], D, E, subs)
        key = tuple(chain)
        require(key not in result, "duplicate predicted series")
        result[key] = count, p**(sum(F[:-1])-ell)
    build([])
    return result


def check(name, p, a, moduli, steps, expected):
    n = prod(moduli)
    N = n*p**a
    add, inverse, subgroup, subs = make_group(p, a, moduli)
    A = frozenset((x % p**a)*n + y for x, y in steps)
    require(0 in A and all(inverse(x) in A for x in A), "symmetric input")
    seen, queue = {0}, [0]
    for x in queue:
        for t in A:
            y = add(x, t)
            if y not in seen:
                seen.add(y)
                queue.append(y)
    require(len(seen) == N, "generation")
    formula = predicted(A, p, a, n, add, inverse, subgroup, subs)
    codes = list(direct(A, N, add, inverse))
    require(len(set(codes)) == len(codes) == expected, "exact-cover count")
    actual = Counter(alternating(A, B, N, add) for B in codes)
    require(actual == {H: exact for H, (exact, _) in formula.items()}, "full periods")
    for H, (_, bound) in formula.items():
        lifts = sum(all(H[j+1] <= periods(B, H[j], add) for j in range(0, len(H)-1, 2))
                    for B in codes)
        require(lifts == bound, "unrestricted choices")
    require(sum(bound == expected for _, bound in formula.values()) == 1, "optimizer")
    print(name, N, "vertices", len(codes), "codes through zero",
          len(actual), "series", sorted(actual.values()))


if __name__ == "__main__":
    check("cyclic", 3, 2, (8,), enumerate([0, 1, 7, 4, 1, 7, 4, 1, 7]), 27)
    check("periodic", 3, 3, (4,), ((x, (0, 1, 3)[x % 3]) for x in range(27)), 729)
    check("gap", 3, 4, (2,), ((u+9*v, int(u != 0))
                             for u, v in product(range(-1, 2), repeat=2)), 243)
    check("two generators", 3, 2, (2, 2), enumerate([0, 1, 1, 2, 1, 1, 2, 1, 1]), 3)
    check("equal indices", 5, 3, (2, 2),
          ((x, (0, 1, 2, 2, 1)[x % 5]) for x in range(-12, 13)), 125)
    print("PASS")
