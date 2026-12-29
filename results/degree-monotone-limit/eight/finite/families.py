"""Exact path certificates for the sharpness and padding examples. Uses no graph library."""

from collections import Counter, defaultdict


def require(condition, detail):
    if not condition:
        raise ValueError(detail)


def graph(base, extra):
    require(base in (0, 84, 136, 168, 252) and extra in range(3), (base, extra))
    stars = 1 if base == 136 else base // 84
    groups, hubs, fixed = (8, 4, 4) if base == 136 else (20 - 2 * stars, 8, 10)
    y_count = 3 * groups
    half = y_count // 2
    rows = fixed + extra
    names = {}
    adj = []

    def vertex(key):
        if key not in names:
            names[key] = len(adj)
            adj.append(set())
        return names[key]

    def edge(a, b):
        i, j = vertex(a), vertex(b)
        require(i != j and j not in adj[i], ("bad edge", a, b))
        adj[i].add(j)
        adj[j].add(i)

    for i in range(groups):
        edge(("w", i, 0), ("w", i, 1))
        for j in range(2):
            edge(("w", i, j), ("B", (2 * i + j) % hubs))
        for a in range(4):
            edge(("h", i, a), ("w", i, a // 2))
            if a < 3:
                edge(("h", i, a), ("Y", 3 * i + a))
    for t in range(half):
        edge(("Y", t), ("Y", t + half))

    for a in range(stars):
        center = ("c", a)
        start = 2 * groups + 4 * a
        edge(center, ("B", start % hubs))
        for j in range(3):
            arm = ("arm", a, j)
            edge(center, arm)
            edge(arm, ("B", (start + 1 + j) % hubs))
            edge(arm, ("h", groups + a, j))
            edge(arm, ("h", groups + a, j + 3) if base == 136 else ("U", a, j))

    cycle = []
    for k in range(18 if base == 136 else 9):
        for i in range(groups + stars):
            if i < groups and k >= 9:
                continue
            if i >= groups:
                a = k % 6 if base == 136 else k // 3
            else:
                a = k % 4 if k < 8 else 3
            z = ("z", i, k)
            edge(z, ("h", i, a))
            cycle.append(z)
    for t, z in enumerate(cycle):
        edge(("x", t), z)
        edge(("x", t), cycle[t - 1])

    for i in range(rows):
        for a in range(5):
            edge(("r", i, a), ("r", i, a + 1))
        edge(("r", i, 0), ("r", (i + 1) % rows, 5))
        edge(("A", i), ("r", i, 1))
        edge(("A", i), ("r", (i + 1) % rows, 4))
    for i in range(fixed):
        edge(("D", i), ("r", i, 2))
        edge(("D", i), ("r", (i - 3) % fixed, 3))
        target = fixed + i if i < extra else i
        edge(("A", target), ("q", 3 * i))
        edge(("A", target), ("q", 3 * i + 1))
        edge(("D", i), ("q", 3 * i + 2))
    for j in range(extra):
        edge(("A", j), ("r", fixed + j, 2))
        edge(("A", j), ("r", fixed + j, 3))
    for j in range(fixed // 2):
        edge(("D", 2 * j), ("D", 2 * j + 1))
    for t in range(6 * fixed):
        edge(("y", t), ("q", t // 2))
        slot = t - y_count
        other = ("Y", t) if slot < 0 else ("U", slot // 6, slot % 6 // 2)
        edge(("y", t), other)
    return list(names), [tuple(sorted(row)) for row in adj], [names[("c", a)] for a in range(stars)]


def check(base, extra):
    name, adj, centers = graph(base, extra)
    stars = len(centers)
    n = len(adj)
    d = [len(row) for row in adj]
    e = sum(d) // 2
    if base == 136:
        counts = [122, 142, 66, 4]
        n0, e0 = 334, 477
    else:
        counts = [260 - 9*stars, 310 - 12*stars, 140 - 5*stars, 8]
        n0, e0 = 718 - 26*stars, 1025 - 37*stars
    expected = {i: c + extra * k for i, (c, k) in
                enumerate(zip(counts, [2, 4, 1, 0]), 2)}
    require(Counter(d) == expected, Counter(d))
    require((n, e, 718 * e - 1025 * n) ==
            (n0 + 7*extra, e0 + 10*extra, base + 5*extra), (n, e))
    seen = {0}
    stack = [0]
    while stack:
        for v in adj[stack.pop()]:
            if v not in seen:
                seen.add(v)
                stack.append(v)
    require(len(seen) == n, "disconnected")

    bit = [1 << i for i in range(n)]
    universe = (1 << n) - 1
    ge = {k: sum(bit[i] for i in range(n) if d[i] >= k) for k in set(d)}
    visited = 0

    def paths(root, direction, raise_root):
        # Return paths starting at root. For direction -1 their reversals
        # are increasing, with the raised label used only at the root.
        nonlocal visited
        stack = [((root,), bit[root])]
        while stack:
            path, used = stack.pop()
            visited += 1
            require(visited <= 250000, "local path budget")
            yield path, used
            if len(path) >= 8:
                continue
            u = path[-1]
            level = d[u] + int(raise_root and u == root)
            for v in adj[u]:
                if not (used & bit[v]) and direction * (d[v] - level) >= 0:
                    stack.append((path + (v,), used | bit[v]))

    g = [0] * n
    for u in range(n):
        for path, _ in paths(u, 1, False):
            require(len(path) < 8, ("original eight", path))
            v = path[-1]
            g[v] = max(g[v], len(path))
    for center in centers:
        require(g[center] == 5, ("center g", g[center]))
        require(Counter(d[v] for v in adj[center]) == {5: 1, 4: 3}, "center b,t")
        require(all(any(d[w] == 5 for w in adj[v]) for v in adj[center] if d[v] == 4),
                "the three equal neighbors must be nonpeaks")

    # For each length choose one raised suffix per possible starting vertex.
    # starts[k] lists its possible roots. touches[k][v] lists exactly those
    # chosen suffixes visiting v. One choice is enough if it covers the graph.
    starts = [0] * 9
    touches = [[0] * n for _ in range(9)]
    suffix = [defaultdict(list) for _ in range(n)]
    for v in range(n):
        for path, used in paths(v, 1, True):
            k = len(path)
            suffix[v][k].append((path, used))
            if not (starts[k] & bit[v]):
                starts[k] |= bit[v]
                for u in path:
                    touches[k][u] |= bit[v]

    cover = [0] * n
    ready = Counter()
    for u in range(n):
        end7 = internal8 = False
        for rev, left in paths(u, -1, True):
            a = len(rev)
            end7 |= a == 7
            if a < 8:
                # Prefix through u, inserted edge uv, chosen suffix from v.
                k = 8 - a
                candidates = starts[k] & ge[d[u]]
                for w in rev:
                    candidates &= ~touches[k][w]
                cover[u] |= candidates
            # A single-raise witness using only old edges can survive a
            # second raise. Check the outgoing inequality at that vertex.
            for tail, right in suffix[u][9 - a]:
                if left & right != bit[u]:
                    continue
                internal8 = True
                path = rev[::-1] + tail[1:]
                require(len(path) == 8, ("witness length", path))
                bad = 0
                for w, z in zip(path, path[1:]):
                    if w != u and d[w] + 1 > d[z] + int(z == u):
                        bad |= bit[w]
                cover[u] |= universe & ~bad
        require(end7 or internal8, ("unready", name[u]))
        ready["ending7" if end7 else "internal8_only"] += 1

    # Use all higher-degree vertices, breaking ties by index, as the
    # forward orientation. Check only remaining exceptions in reverse.
    exceptions = 0
    covered_pairs = 0
    missing = []
    for u in range(n):
        forward = (ge[d[u]] & (~((1 << (u + 1)) - 1) | ge.get(d[u] + 1, 0)))
        forward &= ~sum(bit[v] for v in adj[u])
        covered_pairs += forward.bit_count()
        left = forward & ~cover[u]
        exceptions += left.bit_count()
        require(exceptions <= 10000, "exception budget")
        while left:
            pos = left & -left
            v = pos.bit_length() - 1
            left ^= pos
            if not (cover[v] & bit[u]):
                missing.append((name[u], name[v]))
    require(covered_pairs == n * (n - 1) // 2 - e, ("pair count", covered_pairs))
    require(not missing, ("uncovered", len(missing), missing[:12]))
    print(n, e, 718*e - 1025*n, max(g), ready["ending7"],
          ready["internal8_only"], covered_pairs, exceptions, visited)
    return n, 718*e - 1025*n


if __name__ == "__main__":
    print("n e D max_order end7 internal8_only nonedges reversed path_prefixes")
    for base in (0, 84, 136, 168, 252):
        for extra in range(3):
            check(base, extra)
