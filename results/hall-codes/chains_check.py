"""Compare direct cyclic-group chains with the divisor parametrization.

Subgroups are recorded by their indices: projection to index d is reduction
modulo d. No chain, period, or exponent is imported from another checker.
"""
from functools import lru_cache
from itertools import combinations, product
from math import gcd


def check(condition, message):
    if not condition:
        raise ArithmeticError(message)


def divisors(n):
    return tuple(d for d in range(1, n + 1) if n % d == 0)


def prime(n):
    return n > 1 and all(n % d for d in range(2, 1 + int(n ** 0.5)))


def log_power(n, p):
    k = 0
    while n > 1 and n % p == 0:
        n //= p
        k += 1
    check(n == 1, "size is not a power of p")
    return k


def geometry(A, N):
    """Direct projections and every translation stabilizing each image."""
    ds = divisors(N)
    images = {d: frozenset(x % d for x in A) for d in ds}
    periods = {
        d: frozenset(h for h in range(d)
                     if frozenset((x + h) % d for x in images[d]) == images[d])
        for d in ds
    }
    return ds, images, periods


def direct_chains(N, ds, images, periods, mode="full"):
    """Enumerate T1--T3 by projection, including the initial period kernel.

    'weak' permits any nonzero initial period kernel when A is periodic;
    'full-initial' keeps that kernel full and weakens only the later steps.
    The final odd subgroup is allowed to equal the whole group.
    """
    initial = N // len(periods[N])
    starts = (initial,) if mode != "weak" else tuple(
        d for d in ds if d % initial == 0
        and (d < N if initial < N else d == N))

    @lru_cache(None)
    def visit(d):
        found = []
        for e in ds:
            if e >= d or d % e or len(images[d]) != len(images[e]):
                continue
            for f in ds:
                if e % f or (f >= e and f != 1):
                    continue
                kernel = frozenset(range(0, e, f))
                if not kernel <= periods[e]:
                    continue
                if mode == "full" and kernel != periods[e]:
                    continue
                if f == 1:
                    if len(images[e]) == e:  # T3
                        found.append((d, e, 1))
                else:
                    found.extend((d, e) + tail for tail in visit(f))
        return tuple(found)

    return sorted(chain for d in starts for chain in visit(d))


def layer_data(A, p, a, n):
    """Find branching positions and label-difference subgroup indices."""
    ell = log_power(len(A), p)
    P = p ** a
    check(ell >= 1 and n > 0 and gcd(P, n) == 1, "invalid group data")
    check(prime(p) and 0 in A and gcd(P * n, *A) == 1, "not generating")
    active = []
    for i in range(a):
        children = {}
        for x in A:
            children.setdefault(x % (p ** i), set()).add((x // (p ** i)) % p)
        if any(len(v) > 1 for v in children.values()):
            active.append(i)
    viable = (len({x % P for x in A}) == len(A)
              and len(active) == ell and P * n > len(A))
    if not viable:
        return None
    g = tuple(alpha - r for r, alpha in enumerate(active)) + (a - ell,)
    q = []
    for alpha in active:
        first = {}
        d = n
        for x in sorted(A):
            prefix = x % (p ** alpha)
            if prefix in first:
                d = gcd(d, (x % n) - first[prefix])
            else:
                first[prefix] = x % n
        q.append(d)
    q = tuple(q) + (n,)
    K = tuple(p ** h * d for h, d in zip(g, q))
    check(K[0] == 1 and all(v % u == 0 for u, v in zip(K, K[1:])),
          "layer indices do not form a divisor chain")
    return tuple(active), g, q, K


def runs(values):
    start = 0
    for i in range(1, len(values) + 1):
        if i == len(values) or values[i] != values[start]:
            yield start, i - 1
            start = i


def predicted_chains(p, a, n, data, mode="full"):
    """Enumerate every sequence (1), then impose (3) for full periods."""
    active, g, q, K = data
    ell = len(active)
    terminal = K.index(K[-1])
    found = []

    def visit(prefix):
        r = len(prefix)
        if r == ell + 1:
            d = tuple(prefix)
            F = tuple(p ** h * v for h, v in zip(g, d))
            if mode == "full" and any(
                    F[i - 1] < F[i] and K[i - 1] % F[i] == 0
                    for i in range(1, ell + 1)):
                return
            if mode == "weak" and K[-2] == K[-1] and F[-2] != F[-1]:
                return
            if mode == "full-initial" and F.index(F[-1]) != terminal:
                return
            blocks = list(runs(F))
            s = blocks[-1][0]
            check(1 <= s <= ell, "missing ordinary block")
            chain = [p ** (a - ell + s) * n]
            for u, v in reversed(blocks[:-1]):
                chain.extend((p ** (active[v] + 1) * d[u],
                              p ** active[u] * d[u]))
            found.append((tuple(chain), F))
            return
        for d in ((n,) if r == ell else divisors(q[r])):
            if not prefix or d % prefix[-1] == 0:
                visit(prefix + [d])

    visit([])
    return sorted(found)


def chain_exponent(chain, images, p, ell):
    """Evaluate (5) from actual even-stage quotient cardinalities."""
    value = -ell
    previous = ell
    for index in chain[::2]:
        size = len(images[index])
        height = log_power(size, p)
        check(index % size == 0, "nonintegral kappa")
        value += (previous - height) * (index // size)
        previous = height
    check(previous == 0, "nontrivial final image")
    return value


def verify(A, p, a, n, weak=False):
    N = p ** a * n
    check(A == frozenset(x % N for x in A), "noncanonical residues")
    data = layer_data(A, p, a, n)
    ds, images, periods = geometry(A, N)
    direct = direct_chains(N, ds, images, periods)
    check(len(direct) == len(set(direct)), "duplicate direct chain")
    if data is None:
        check(not direct, "chain exists for a nonviable input")
        if weak:
            for mode in ("weak", "full-initial"):
                check(not direct_chains(N, ds, images, periods, mode),
                      "weak chain exists for a nonviable input")
        return 0, 0, None
    active, g, q, K = data
    ell = len(active)
    b = K.index(K[-1])
    B = {i for i in range(1, b) if K[i - 1] < K[i]}
    J = {i for i in range(1, b) if g[i - 1] < g[i]}
    longest_unique = all(
        q[i] == q[i - 1] if i in J else prime(q[i] // q[i - 1])
        for i in B)
    lengths = {(len(c) - 1) // 2 for c in direct}
    check(lengths == set(range(1 + len(J), 2 + len(B))), "length spectrum")
    longest = [c for c in direct if (len(c) - 1) // 2 == 1 + len(B)]
    check((len(longest) == 1) == longest_unique, "longest uniqueness test")
    weak_count = 0
    canonical = None
    for mode in (("full", "weak", "full-initial") if weak else ("full",)):
        predicted = predicted_chains(p, a, n, data, mode)
        actual = direct if mode == "full" else direct_chains(N, ds, images, periods, mode)
        expected = [c for c, F in predicted]
        check(len(expected) == len(set(expected)), "divisor-to-chain collision")
        check(actual == expected, mode + " complete chain-list mismatch")
        if mode == "full":
            cuts = {frozenset(i for i in range(1, b) if F[i - 1] < F[i])
                    for chain, F in predicted}
            optional = sorted(B - J)
            allowed = {frozenset(J | {i for i, take in zip(optional, choices) if take})
                       for choices in product((False, True), repeat=len(optional))}
            check(cuts == allowed, "full cut-set spectrum")
        values = []
        for chain, F in predicted:
            E = chain_exponent(chain, images, p, ell)
            check(E == sum(F[:-1]) - ell, "exponent identity")
            values.append((E, chain))
            if F == K:
                canonical = chain
        maximum = sum(K[:-1]) - ell
        check(values and max(E for E, c in values) == maximum, "exponent bound")
        check([c for E, c in values if E == maximum] == [canonical],
              "canonical sequence is not the unique exponent optimizer")
        if mode != "full":
            weak_count += len(actual)
    return len(direct), weak_count, (K, len(longest), sum(K[:-1]) - ell)


def graph(p, a, n, pairs):
    P = p ** a
    inverse = pow(P, -1, n) if n > 1 else 0
    return frozenset((x % P) + P * (((y - (x % P)) * inverse) % n) for x, y in pairs)


def symmetric_sets(N):
    orbits = []
    for x in range(1, N):
        if x <= (-x) % N:
            orbits.append(frozenset((x, (-x) % N)))
    for choices in product((False, True), repeat=len(orbits)):
        yield frozenset({0}.union(*(v for v, take in zip(orbits, choices) if take)))


def parameters(N, size):
    for p in (2, 3, 5, 7, 11, 13):
        a, n = 0, N
        while n % p == 0:
            a, n = a + 1, n // p
        if a and 1 < size <= p ** a:
            rest = size
            while rest % p == 0:
                rest //= p
            if rest == 1:
                yield p, a, n


def main():
    total = viable = chains = weak_chains = 0

    def run(A, p, a, n, weak=False):
        nonlocal total, viable, chains, weak_chains
        c, w, result = verify(A, p, a, n, weak)
        total += 1
        viable += bool(c)
        chains += c
        weak_chains += w
        return result

    # Exhaust every symmetric neighborhood of the stated sizes, including
    # noninjective projections and branching failures, in these small groups.
    for N in (2, 3, 4, 5, 6, 8, 9, 10, 12, 15, 16, 18, 20, 24, 25, 27, 30):
        for A in symmetric_sets(N):
            if gcd(N, *A) == 1:
                for p, a, n in parameters(N, len(A)):
                    run(A, p, a, n)
    # Remove symmetry as a restriction in an additional exhaustive family.
    for N in range(2, 13):
        for size in range(2, N + 1):
            for p, a, n in parameters(N, size):
                for rest in combinations(range(1, N), size - 1):
                    A = frozenset((0,) + rest)
                    if gcd(N, *A) == 1:
                        run(A, p, a, n)

    cases = [
        ("72", 3, 2, 8, graph(3, 2, 8, enumerate((0, 1, 7, 4, 1, 7, 4, 1, 7))),
         ((1, 4, 8), 2, 3)),
        ("prime nongap", 3, 2, 4,
         graph(3, 2, 4, ((x, (0 if x == 0 else 2) if x % 3 == 0
                          else (1 if x % 3 == 1 else -1)) for x in range(9))),
         ((1, 2, 4), 1, 1)),
        ("prime gap", 3, 4, 2,
         graph(3, 4, 2, ((u + 9 * v, int(u != 0))
                         for u in (-1, 0, 1) for v in (-1, 0, 1))),
         ((1, 6, 18), 2, 5)),
        ("mixed prime jumps", 2, 3, 45,
         graph(2, 3, 45, ((x, (x & 1) + 3 * ((x >> 1) & 1)
                          + 15 * ((x >> 2) & 1)) for x in range(8))),
         ((1, 3, 15, 45), 1, 16)),
        ("composite jump", 3, 3, 20,
         graph(3, 3, 20, ((x, (0 if x == 0 else 10) if x % 3 == 0
                           else (1 if x % 3 == 1 else -1)) for x in range(27))),
         ((1, 10, 10, 20), 3, 18)),
        ("periodic multiple blocks", 3, 3, 8,
         graph(3, 3, 8, ((x, (0, 1, 7, 4, 1, 7, 4, 1, 7)[x % 9])
                         for x in range(27))), ((1, 4, 8, 8), 2, 10)),
        ("nonviable branching", 5, 2, 1, frozenset((0, 1, 24, 5, 20)), None),
        ("noninjective projection", 3, 1, 4, frozenset((0, 1, 4)), None),
        ("complete group", 3, 2, 1, frozenset(range(9)), None),
    ]
    # Both periodic and aperiodic graph families, with repeated K-values.
    for h in (2, 3):
        for periodic in (False, True):
            n = 2 ** (h - int(periodic))
            pairs = ((x, (0 if periodic or x == 0 else n // 2)
                      if x % 3 == 0 else (1 if x % 3 == 1 else -1))
                     for x in range(3 ** h))
            cases.append(("periodic" if periodic else "aperiodic", 3, h, n,
                          graph(3, h, n, pairs), None))
    for name, p, a, n, A, expected in cases:
        result = run(A, p, a, n, weak=True)
        if expected is not None:
            check(result == expected, name + " fixed result")
        ds, images, periods = geometry(A, p ** a * n)
        full = direct_chains(p ** a * n, ds, images, periods)
        weak = direct_chains(p ** a * n, ds, images, periods, "weak")
        if name == "72":
            check(full == [(72, 9, 1), (72, 18, 6, 3, 1), (72, 36, 12, 3, 1)],
                  "72 fixed complete list")
            check([chain_exponent(c, images, p, 2) for c in full] == [0, 1, 3],
                  "72 fixed exponents")
        if name in ("periodic", "aperiodic"):
            maxima = tuple(max((len(c) - 1) // 2 for c in group)
                           for group in (full, weak))
            check(maxima == ((1, a - 1) if name == "periodic" else (2, a)),
                  name + " fixed full/weak maximum lengths")
        print(name, "p=", p, "a=", a, "n=", n, "result=", result)
    check(total > 1000 and viable > 100 and total > viable, "insufficient coverage")
    print("cases", total, "viable", viable, "nonviable", total - viable,
          "full chains", chains, "weak comparison chains", weak_chains)
    print("PASS")


if __name__ == "__main__":
    main()
