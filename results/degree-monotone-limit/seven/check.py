"""Direct simple-path checks for the six blocks and their packing arithmetic."""
from collections import Counter, defaultdict
from itertools import combinations


def make():
    graph = defaultdict(set)

    def join(u, v):
        if not (u != v and v not in graph[u]):
            raise AssertionError('check.py failed at check 10')
        graph[u].add(v)
        graph[v].add(u)

    for i in range(4):
        x, a, b, c, y = [letter + str(i) for letter in "xabcy"]
        join(x, a)
        join(a, b)
        join(b, c)
        join(c, y)
        join(x, "y" + str(i ^ 1))
        join(a, "AB"[i // 2])
        join(b, "BA"[i // 2])
        join(c, "C")
    return dict(graph)


def auxiliary(t, long_path=False):
    """For t >= 2 use the cycle, or for t = 3 use a six-vertex path."""
    if not (t >= 2 and (not long_path or t == 3)):
        raise AssertionError('check.py failed at check 29')
    graph = defaultdict(set)

    def join(u, v):
        if not (u != v and v not in graph[u]):
            raise AssertionError('check.py failed at check 33')
        graph[u].add(v)
        graph[v].add(u)

    for i in range(t):
        for j in (0, 1):
            x, a, b, c, y = [(k, i, j) for k in "xabcy"]
            join(x, a)
            join(a, b)
            join(b, c)
            join(c, y)
            join(x, ("y", i, 1-j))
            join(a, ("H", i, 0))
            join(c, ("H", i, 1))
            join(b, ("H", (i+1) % t, j))
            if not long_path:
                join(("u", i, j), ("H", i, j))
        if not long_path:
            join(("u", i, 0), ("u", i, 1))
            join(("u", i, 0), ("z", i))
            join(("u", i, 1), ("z", (i+1) % t))
    if long_path:
        for i in range(6):
            join(("p", i), ("H", i // 2, i % 2))
            if i > 0:
                join(("p", i-1), ("p", i))
    return dict(graph)


def twin_hubs():
    graph = defaultdict(set)

    def join(u, v):
        if not (u != v and v not in graph[u]):
            raise AssertionError('check.py failed at check 66')
        graph[u].add(v)
        graph[v].add(u)

    for i in range(6):
        x, a, b, c, y = [letter + str(i) for letter in "xabcy"]
        join(x, a)
        join(a, b)
        join(b, c)
        join(c, y)
        join(x, "y" + str(i ^ 1))
        join(a, "ABC"[i // 2])
        join(b, "DE"[i % 2])
        join(c, "BCA"[i // 2])
    join("D", "E")
    return dict(graph)


def excess_seventeen():
    graph = defaultdict(set)

    def join(u, v):
        if not (u != v and v not in graph[u]):
            raise AssertionError('check.py failed at check 88')
        graph[u].add(v)
        graph[v].add(u)

    for i in range(9):
        x, a, b, c, y = [letter + str(i) for letter in "xabcy"]
        join(x, a)
        join(a, b)
        join(b, c)
        join(c, y)
        join(x, "y" + str((i+1) % 9))
        join(a, "AABBCCDDE"[i])
        join(b, "HHIIIKKLL"[i])
        join(c, "BBCCDDEEA"[i])
    join("H", "I")
    join("K", "L")
    join("H", "Z")
    for i in (0, 1):
        t, u, v = [letter + str(i) for letter in "tuv"]
        join("Z", t)
        join(t, u)
        join(u, v)
        join(u, "AE"[i])
        join(v, "KL"[i])
        join(v, "s")
    return dict(graph)


def blocks(r):
    """Numbers of 42-vertex blocks and cycle parameter (zero for no cycle)."""
    if r == 0:
        return 0, 0
    if r == 3:
        return 2, 0
    if r in (13, 19, 22):
        return 1, (r-13) // 3
    if r % 3 == 0:
        return 0, r // 3
    if r % 3 == 1:
        return 0, (r+23) // 3
    return 1, (r+10) // 3


def verify(graph):
    labels = {x: len(graph[x]) for x in graph}

    def walk(v, seen, remaining, backwards=False):
        if remaining == 1:
            return True
        for u in graph[v]:
            if u in seen:
                continue
            if backwards and labels[u] > labels[v]:
                continue
            if not backwards and labels[u] < labels[v]:
                continue
            if walk(u, seen | {u}, remaining - 1, backwards):
                return True
        return False

    def forbidden():
        return any(walk(x, {x}, 7) for x in graph)

    reached = {next(iter(graph))}
    stack = list(reached)
    while stack:
        for v in graph[stack.pop()] - reached:
            reached.add(v)
            stack.append(v)
    if not (len(reached) == len(graph)):
        raise AssertionError('check.py failed at check 157')
    if not (all(x not in graph[x] and all(x in graph[y] for y in graph[x])
               for x in graph)):
        raise AssertionError('check.py failed at check 158')
    if not (not forbidden()):
        raise AssertionError('check.py failed at check 160')
    for x in graph:
        labels[x] += 1
        if not (walk(x, {x}, 6, True) or forbidden()):
            raise AssertionError(x)
        labels[x] -= 1
    count = 0
    for x, y in combinations(graph, 2):
        if y in graph[x]:
            continue
        graph[x].add(y)
        graph[y].add(x)
        labels[x] = len(graph[x])
        labels[y] = len(graph[y])
        if not (forbidden()):
            raise AssertionError((x, y))
        count += 1
        graph[x].remove(y)
        graph[y].remove(x)
        labels[x] = len(graph[x])
        labels[y] = len(graph[y])
    return len(graph), sum(labels.values()) // 2, count


if __name__ == "__main__":
    graph = make()
    if not (Counter(map(len, graph.values())) == {2: 8, 3: 12, 4: 3}):
        raise AssertionError('check.py failed at check 184')
    n, m, count = verify(graph)
    if not ((n, m, count) == (23, 32, 221)):
        raise AssertionError('check.py failed at check 186')
    print(f"n={n} edges={m} connected=yes forbidden=no ready={n} insertions={count}")
    for t, use_path in [(2, False), (3, False), (3, True)]:
        n, m, count = verify(auxiliary(t, use_path))
        if not ((n, m) == ((42, 59) if use_path else (15*t, 21*t))):
            raise AssertionError('check.py failed at check 190')
        print(f"n={n} edges={m} connected=yes forbidden=no ready={n} insertions={count}")
    n, m, count = verify(twin_hubs())
    if not ((n, m, count) == (35, 49, 546)):
        raise AssertionError('check.py failed at check 193')
    print(f"n={n} edges={m} connected=yes forbidden=no ready={n} insertions={count}")
    n, m, count = verify(excess_seventeen())
    if not ((n, m, count) == (62, 87, 1804)):
        raise AssertionError('check.py failed at check 196')
    print(f"n={n} edges={m} connected=yes forbidden=no ready={n} insertions={count}")
    # Independent packing calculation with only the six checked graphs.
    # The minimum here is over these packings, not over all saturated graphs.
    generators = ((23, 32), (30, 42), (35, 49), (42, 59), (45, 63), (62, 87))
    cost = [0]
    for order in range(1, 184 + 23):
        cost.append(min((m + cost[order-n] for n, m in generators if n <= order),
                        default=float("inf")))
    for n in range(184, 184+23):
        r = (-32*n) % 23
        a, t = blocks(r)
        if not (t == 0 or t >= 2):
            raise AssertionError('check.py failed at check 208')
        order = 42*a + 15*t
        if not (order <= 195 and (n-order) % 23 == 0 and n >= order):
            raise AssertionError('check.py failed at check 210')
        size = 59*a + 21*t + 32*((n-order)//23)
        if not (0 <= 23*size-32*n <= r+23):
            raise AssertionError('check.py failed at check 212')
        if r in (7, 14, 16, 20):
            extra = {7: 0, 14: 35, 16: 45, 20: 42}[r]
            if not (n >= 35+extra and (n-35-extra) % 23 == 0):
                raise AssertionError('check.py failed at check 215')
            size = (n-35-extra)//23*32 + 49 + {0: 0, 35: 49, 45: 63, 42: 59}[extra]
        if r == 17:
            if not ((n-62) % 23 == 0):
                raise AssertionError('check.py failed at check 218')
            size = 87 + (n-62)//23*32
        if not (size == (32*n+22)//23 + int(r in (1, 2, 3, 4, 5, 8, 10, 11))):
            raise AssertionError('check.py failed at check 220')
        if not (size == cost[n]):
            raise AssertionError('check.py failed at check 221')
        if not (size == (32*n+22)//23 + int(n % 23 in (2, 4, 5, 9, 10, 15, 17, 20))):
            raise AssertionError('check.py failed at check 222')
    print("All 23 residues agree with the independent six-block packing calculation")
