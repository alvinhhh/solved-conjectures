"""Find threshold-stable matchings and check them against every pair of agents.

The input to solve is a list of strict preference lists on agents 0 through N-1.
The output consists of the matched pairs and the case that produced them.
Running this file checks the construction and finite instances of the lower bounds.
"""
from collections import Counter, deque
from fractions import Fraction
from itertools import combinations, product
from math import comb
from random import Random


def require(condition, message):
    if not condition:
        raise ValueError(message)


def check(lists, matching):
    """Independently recompute all ranks and gains directly from the input."""
    N = len(lists)
    require(N >= 8 and N % 2 == 0, "Expected an even number of agents, at least eight")
    partner = [None] * N
    for a, b in matching:
        require(0 <= a < N and 0 <= b < N and a != b, "Invalid matched pair")
        require(partner[a] is partner[b] is None, "An agent occurs in two pairs")
        partner[a], partner[b] = b, a
    require(None not in partner, "Incomplete matching")
    ranks = [{b: pos for pos, b in enumerate(row)} for row in lists]
    for a, row in enumerate(lists):
        require(len(row) == N - 1 and set(row) == set(range(N)) - {a}, "A preference list is not a permutation of the other agents")
    for a, b in combinations(range(N), 2):
        gain = min(ranks[a][partner[a]] - ranks[a][b], ranks[b][partner[b]] - ranks[b][a])
        if gain >= N // 2 - 1:
            raise ValueError(f"Agents {a} and {b} can both gain at least {gain} ranks")


def mates(M):
    return {x: y for a, b in M for x, y in [(a, b), (b, a)]}


def finish(vertices, edges=()):
    edges = list(edges)
    hit = mates(edges)
    left = [v for v in vertices if v not in hit]
    require(len(left) % 2 == 0, "An odd number of agents remain")
    return edges + list(zip(left[::2], left[1::2]))


def greedy(vertices, ok):
    free = set(vertices)
    M = []
    for a, b in combinations(vertices, 2):
        if a in free and b in free and ok(a, b):
            free.remove(a)
            free.remove(b)
            M.append((a, b))
    return M, free


def avoid_last(U, ok):
    """Consider augmenting paths through one or two matched edges."""
    M, free = greedy(U, ok)
    if not free:
        return M
    require(len(free) == 2, "Too many exposed vertices after the greedy pass")
    a, b = sorted(free)
    p = mates(M)
    choices = ((A, B) for A in p if ok(a, A) for B in p if A != B and ok(b, B))
    for A, B in choices:
        if p[A] == B:
            return [(a, A), (b, B)] + [(x, y) for x, y in M if A not in (x, y)]
        if ok(p[A], p[B]):
            return [(a, A), (b, B), (p[A], p[B])] + [(x, y) for x, y in M
                                                       if A not in (x, y) and B not in (x, y)]
    raise ValueError("missing short augmentation")


def release(W, M, H):
    """Return a nonedge and residual matching, or the special component labels."""
    p = mates(M)

    def remove(S):
        return [(a, b) for a, b in M if a not in S and b not in S]

    for u, v in combinations(W, 2):
        if p[u] != v and H[u][v] and not H[p[u]][p[v]]:
            return (p[u], p[v], [(u, v)] + remove({u, v})), None

    def component(adj):
        lab = {}
        for start in W:
            if start in lab:
                continue
            lab[start] = start
            q = deque([start])
            while q:
                u = q.popleft()
                for v in W:
                    if v not in lab and adj(u, v):
                        lab[v] = start
                        q.append(v)
        return lab

    def rel(u, v):
        return H[u][p[v]]

    lab = component(rel)
    for a, b in combinations(W, 2):
        if lab[a] != lab[b] or p[a] == b or rel(a, b):
            continue
        q, pred = deque([a]), {a: None}
        while b not in pred:
            u = q.popleft()
            for v in W:
                if v not in pred and rel(u, v):
                    q.append(v)
                    pred[v] = u
        path = [b]
        while path[-1] != a:
            path.append(pred[path[-1]])
        for u, v, w in zip(path, path[1:], path[2:]):
            if p[u] != w:
                return (p[u], w, [(u, p[v]), (v, p[w])] + remove({u, v, w})), None
        raise ValueError("no path triple")
    return None, component(lambda u, v: H[u][v])


def solve(lists):
    """Find a perfect matching in which no pair gains n-1 ranks on both sides."""
    N = len(lists)
    require(N >= 8 and N % 2 == 0, "Expected an even number of agents, at least eight")
    n = N // 2
    V = range(N)
    R = [[N] * N for _ in V]
    for a, row in enumerate(lists):
        for pos, b in enumerate(row, 1):
            R[a][b] = pos
    T = [row[n-1] for row in lists]
    L = [row[-1] for row in lists]
    H = [[max(R[a][b], R[b][a]) < n for b in V] for a in V]
    # One scan over original edges removes all augmenting paths of length three.
    orig, free = greedy(V, lambda a, b: H[a][b])
    M = []
    for a, b in orig:
        left = [v for v in free if H[a][v]][:2]
        right = [v for v in free if H[b][v]][:2]
        aug = next(((u, v) for u in left for v in right if u != v), None)
        if aug:
            u, v = aug
            M.extend([(u, a), (b, v)])
            free.difference_update([u, v])
        else:
            M.append((a, b))

    def ok(a, b):
        return L[a] != b and L[b] != a

    def wants(a, b, z):
        return R[a][z] - R[a][b] >= n - 1

    # An exchange covering an exposed agent permits just one more internal test.
    for _ in range(2):
        U = [v for v in V if v in free]
        W = [v for v in V if v not in free]
        require(all(not H[a][b] for a, b in combinations(U, 2)), "The exposed set is not independent")
        if len(U) <= 2:
            return M + finish(U), "small"
        x = next((a for a in U if not any(ok(a, b) for b in U if b != a)), None)
        if x is None:
            if len(U) == 4:
                a, *rest = U
                for b in rest:
                    edges = finish(U, [(a, b)])
                    p = mates(edges)
                    if not any(wants(i, j, p[i]) and wants(j, i, p[j])
                               for i, j in combinations(U, 2)):
                        return M + edges, "four"
                raise ValueError("failed triangle")
            return M + avoid_last(U, ok), "dense"
        O = [v for v in U if v != x]
        for u in O:
            if L[u] != x:
                return M + finish(U, [(x, u)]), "near star"
        for u in O:
            v = T[u]
            if v not in O:
                return M + finish(U, [(x, u)]), "star"
            for z in O:
                if z != u and z != v and not wants(v, u, z):
                    return M + finish(U, [(x, u), (v, z)]), "star window"
        bridge = next(((u, a) for u in U for a in W if H[u][a]), None)
        if not bridge:
            break
        u, a = bridge
        free.remove(u)
        free.add(mates(M)[a])
        M = [(i, j) for i, j in M if a not in (i, j)] + [(u, a)]
    else:
        raise ValueError("second failed core")
    f = {T[u]: u for u in O}
    require(all(R[u][f[u]] == 1 and T[T[u]] != u for u in O), "Invalid permutation of the exposed agents other than the center")
    top = {w: [u for u in lists[w] if u in free and u != x][:3] for w in W}

    def build(a, b, q, extra=(), residual=None):
        first = [(x, a), (b, q)] + list(extra)
        z = T[a]
        if L[a] == x and z in f and z != q:
            first.append((z, f[z] if f[z] != q else T[z]))
        if residual is None:
            hit = mates(first)
            left = [v for v in W if v not in hit]
            residual, singles = greedy(left, lambda u, v: H[u][v])
            require(not singles, "Could not complete the matching within the special components")
        return finish(U, first + residual)

    for a in W:
        if R[a][x] < n:
            b = mates(M)[a]
            if wants(x, b, a) and wants(b, x, top[b][0]):
                a, b = b, a
            leftover = [(i, j) for i, j in M if a not in (i, j)]
            return build(a, b, top[b][0], residual=leftover), "likes center"
    witness, comp = release(W, M, H)
    if witness:
        a, b, residual = witness
        if R[b][a] < n:
            a, b = b, a
        q = next(z for z in top[b] if z not in (L[b], T[a]))
        return build(a, b, q, residual=residual), "released nonedge"
    # Test the best ordinary name and the one possibly vulnerable name.
    for a, b in product(W, repeat=2):
        if not H[a][b]:
            continue
        cand = [next(z for z in top[b] if z not in (L[b], T[a]))]
        if T[a] in f and T[a] != L[b]:
            cand.append(T[a])
        for q in cand:
            if wants(a, b, x) and wants(b, a, q):
                continue
            if L[a] == x and q == T[a] and wants(q, a, b):
                continue
            return build(a, b, q), "released edge"
    low = {w: next(v for v in reversed(lists[w]) if H[w][v]) for w in W}
    # A cross-component pair can take the places of its lowest-ranked neighbors.
    for p, P in product(W, repeat=2):
        a, c = low[p], low[P]
        if comp[p] == comp[P] or wants(p, a, P) or wants(P, c, p):
            continue
        q = next(z for z in top[c] if z not in (L[c], T[a]))
        if L[a] == x and ((T[a] == c and wants(c, a, q)) or
                          (T[a] == P and wants(P, a, p))):
            continue
        return build(a, c, q, [(p, P)]), "two components"
    # The only remaining case has three agents besides the common last choice.
    require(len(O) == 3 and all(sum(H[w]) == 1 for w in W), "The final case requires a triple and disjoint covered edges")
    for alpha, gamma in product(W, repeat=2):
        r = top[gamma][0]
        if alpha == gamma or R[f[r]][alpha] >= n:
            continue
        edges = [(x, T[r]), (f[r], alpha), (r, gamma)]
        if low[alpha] != gamma:
            if R[low[alpha]][low[gamma]] >= n:
                continue
            edges.append((low[alpha], low[gamma]))
        edges.extend((i, j) for i, j in M if alpha not in (i, j) and gamma not in (i, j))
        return edges, "three vertices"
    raise ValueError("missing final repair")


def core(n, size, rng, mode):
    """Generate profiles with one common last choice in the exposed set."""
    m = 2*n - size - 1
    W, O, x = list(range(m)), list(range(m, m + size)), 2*n - 1
    rows = []
    require(len(W) >= n - 2, "Too few outside names for this profile")
    if mode == "three":
        require(n == 5 and size == 3, "The three-vertex example has ten agents")
        z = [O[i] for i in (0, 1, 1, 2, 2, 0)]
        for a in W:
            b = a ^ 1
            j = (a//2 + 1) % 3
            k = (a//2 + 2) % 3
            c = next(t for t in O if t not in (z[a], z[b]))
            rows.append([b, z[a], 2*j, 2*j+1, z[b], 2*k, 2*k+1, c, x])
    elif mode == "two":
        require(n == 6 and size == 3, "The two-component example has twelve agents")
        for a in W:
            same = [b for b in W if b != a and b//4 == a//4]
            good = [b for b in W if b//4 != a//4 and
                    (((b-a)%4 <= 1) if a < 4 else ((a-b)%4 > 1))]
            bad = [b for b in W if b//4 != a//4 and b not in good]
            rows.append(same + good + bad + O + [x])
    else:
        require(m >= n, "Too few covered names for the requested order")
        for a in W:
            others = [b for b in W if b not in (a, a ^ 1)]
            rng.shuffle(others)
            if mode == "favor":
                tail = [others.pop(0)]
                rows.append([a ^ 1, x] + others + O + tail)
            elif mode == "sparse":
                rows.append([a ^ 1] + others[:n-2] + O + others[n-2:] + [x])
            else:
                rows.append([a ^ 1] + others + O + [x])
    for i, a in enumerate(O):
        left, right = O[i-1], O[(i+1) % size]
        if mode == "three":
            must = [w for w in W if z[w ^ 1] == a]
            skip = [w ^ 1 for w in must]
            other = [w for w in W if w not in must + skip]
            row = [left] + must + other[:1] + [right] + skip + other[1:] + [x]
        else:
            order = rng.sample(W, len(W))
            rest = [v for v in O if v not in (a, left, right)]
            row = [left] + order[:n-2] + [right] + order[n-2:] + rest + [x]
        rows.append(row)
    rows.append(rng.sample(W + O, len(W + O)))
    return rows


def test_release():
    W = range(6)
    M = [(0, 1), (2, 3), (4, 5)]
    possible = [e for e in combinations(W, 2) if e not in M]
    count = Counter()
    for mask in range(1 << len(possible)):
        H = [[False]*6 for _ in W]
        for a, b in M + [e for i, e in enumerate(possible) if mask >> i & 1]:
            H[a][b] = H[b][a] = True
        witness, _ = release(W, M, H)
        if witness:
            a, b, left = witness
            require(not H[a][b] and all(H[u][v] for u, v in left), "Invalid exchange witness")
            require(sorted([a, b] + [v for e in left for v in e]) == list(W), "Exchange witness leaves the wrong agents uncovered")
            count["released"] += 1
        else:
            for a, b in combinations(W, 2):
                rest = [v for v in W if v not in (a, b)]
                feasible = any(all(H[u][v] for u, v in finish(rest, [(rest[0], j)]))
                               for j in rest[1:])
                require(feasible == H[a][b], "Unexpected available pair in a special component")
            count["structured"] += 1
    return count


def test_last():
    U = range(6)
    count = Counter()
    for L in product(U, repeat=6):
        # A self pointer stands for a last name outside the exposed set.
        def ok(a, b):
            return L[a] != b and L[b] != a
        if any(not any(a != b and ok(a, b) for b in U) for a in U):
            count["star"] += 1
            continue
        M = avoid_last(U, ok)
        require(all(ok(a, b) for a, b in M), "Exposed matching uses a forbidden pair")
        require(sorted(v for e in M for v in e) == list(U), "Exposed matching has incorrect coverage")
        count["completed"] += 1
    return count


def test_profiles():
    counts = Counter()
    rng = Random(1729)

    def test(lists):
        M, tag = solve(lists)
        check(lists, M)
        counts[tag] += 1
        return tag

    for n in (4, 5, 6, 8, 12, 17, 22):
        for _ in range(120):
            rows = [[v for v in range(2*n) if v != u] for u in range(2*n)]
            for row in rows:
                rng.shuffle(row)
            test(rows)
    for n, size in ((4, 3), (5, 3), (6, 3), (6, 5), (8, 5), (8, 7), (10, 7), (12, 9)):
        for mode in ("favor", "sparse", "closed"):
            for _ in range(18):
                rows = core(n, size, rng, mode)
                test(rows)
                u = 2*n-size-1
                rows[u][n-1], rows[u][1] = rows[u][1], rows[u][n-1]
                test(rows)
                rows[u][n-1], rows[u][1] = rows[u][1], rows[u][n-1]
                v = u+1
                rows[v][0], rows[v][1] = rows[v][1], rows[v][0]
                test(rows)
    require(test(core(5, 3, rng, "three")) == "three vertices",
            "The three-vertex example did not reach its intended case")
    require(test(core(6, 3, rng, "two")) == "two components",
            "The two-component example did not reach its intended case")
    expected = {"small", "four", "dense", "near star", "star", "star window",
                "likes center", "released nonedge", "released edge",
                "two components", "three vertices"}
    require(set(counts) == expected, "Incomplete case coverage")
    require(sum(counts.values()) == 2138, "Missing preference profiles")
    return counts


def test_swaps(n):
    """Enumerate every single arc and insertion position for this circle size."""
    c = n // 8
    m = 2*n - 2*c - 1
    h = (m-1)//2
    base, rank = [], []
    for i in range(m):
        forward = [(i+a) % m for a in range(1, h+1)]
        backward = [(i-a) % m for a in range(1, h+1)]
        row = forward + list(range(m, 2*n)) + backward
        base.append(row)
        rank.append({v: k for k, v in enumerate(row)})
    hits = Counter()
    count = 0
    for i, length, pos in product(range(m), range(1, c+1), range(c)):
        j = (i + length) % m
        old = rank[j][i]
        require(old >= n+c and rank[i][j] < c, "Incorrect arc orientation")
        new = base[j].copy()
        new[old], new[pos] = new[pos], new[old]
        # All other backward partners retain their positions. Test the smallest
        # possible rank of one of them, excluding i in the receiving row.
        best_other = n+c + int(old == n+c)
        require(n+c - rank[i][j] >= n+1 and best_other - pos >= n+1,
                "A disadvantaged endpoint can gain too little")
        require(new[pos] == i and new[best_other] == base[j][best_other],
                "A backward partner changed rank")
        changed = [k for k, v in enumerate(new) if base[j][k] != v]
        require(changed == [pos, old], "Unexpected change in a preference row")
        for k in changed:
            hits["position", j, k] += 1
            hits["name", j, new[k]] += 1
        count += 1
    require(sum(hits.values()) == 4*count, "Incorrect number of changed entries")
    require(Fraction(max(hits.values()), count) == Fraction(1, m*c),
            "Incorrect probe probability")
    return count


def test_constants():
    """Check the deterministic counts and the randomized bounds with integers."""
    for n in range(8, 1025):
        h = n // 8
        k = 3*n // 4 + 1
        require(min(n-1, n-h) > h and 8*(h+1) > n, "Inadequate answer pools")
        require(2*k*h + k < k*(k-1), "Insufficient free pairs in the capped rows")
        require((n+h) - (h+1) == n-1, "Incorrect deterministic gain")
    K = 256
    for n in range(2**22, 2**22 + 8):
        c = n // 8
        m = 2*n - 2*c - 1
        k = n // 2
        require(Fraction(63, 64)**K + Fraction(4*comb(K, 2), m) < Fraction(1, 10),
                "The collision and miss bounds are too large")
        require(m <= 16*(c+1) and n-2*c-1 >= k, "Incorrect circle count")
        require((k*k-16*k)*256 >= 32*n*n and n*n >= 4*m*c, "Insufficient short arcs")


def run():
    profiles = test_profiles()
    graphs = test_release()
    maps = test_last()
    swaps = sum(test_swaps(n) for n in range(8, 49))
    test_constants()
    require(graphs == {"structured": 15, "released": 4081}, "Exchange counts differ")
    require(maps == {"star": 186, "completed": 46470}, "Last-choice counts differ")
    require(swaps == 30828, "Incomplete arc enumeration")
    print("Preference profiles checked", sum(profiles.values()))
    print("Cases reached", len(profiles))
    print("Six-vertex exchange graphs", sum(graphs.values()), dict(graphs))
    print("Six-vertex last-choice maps", sum(maps.values()), dict(maps))
    print("Single-arc swaps checked", swaps)
    print("Exact integer and rational bounds passed")


if __name__ == "__main__":
    run()
