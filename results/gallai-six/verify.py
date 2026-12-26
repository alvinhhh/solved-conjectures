"""Small, serial consistency checks for PROOF.md. No external dependencies.

The graph tests see only edge-colour matrices. They do not use the Gallai
partition for clique detection. These checks are supplementary to the proof.
"""
from itertools import combinations


def B(t):
    return (1 + t % 2) * 5 ** (t // 2)


def Q(t):
    return B(t) + (t - 2 if t >= 3 and t % 2 else 0)


def P(t):
    return 3 if t == 1 else Q(t)


def scalar_checks():
    for n in range(1, 101):
        if not (B(n) <= Q(n) and 10 * Q(n) <= 11 * B(n)):
            raise AssertionError("Failed check at original line 23")
        if not (2 * Q(n - 1) <= B(n)):
            raise AssertionError("Failed check at original line 24")
        if not (B(n - 1) + B(0) <= B(n)):
            raise AssertionError("Failed check at original line 25")
        if not (4 * P(n - 1) <= 3 * B(n)):
            raise AssertionError("Failed check at original line 26")
        for x in range(n + 1):
            y = n - x
            if not (B(x) + B(y) <= B(n) + int(min(x, y) == 0)):
                raise AssertionError("Failed check at original line 29")
            if not (Q(x) + Q(y) <= Q(n) + int(min(x, y) == 0)):
                raise AssertionError("Failed check at original line 30")
        if n >= 4:
            if not (4 * (P(n - 1) + P(n - 2)) <= 3 * B(n)):
                raise AssertionError("Failed check at original line 32")
        if n < 2:
            continue
        if not (4 * Q(n) + 2 * B(n // 2) < B(n + 2)):
            raise AssertionError("Failed check at original line 35")
        if not (P(n - 1) + Q(n - 1) + 1 <= Q(n) + 1):
            raise AssertionError("Failed check at original line 36")
        if not (2 * B((n - 1) // 2) <= B(n - 1)):
            raise AssertionError("Failed check at original line 37")
        if n >= 3:
            if not (4 * P(n - 2) <= B(n) + 4):
                raise AssertionError("Failed check at original line 39")
        if n % 2:
            if not (2 * Q(n) + 2 < B(n + 1)):
                raise AssertionError("Failed check at original line 41")
        for b in range(n):
            cost = B(min(n - b, n - 1)) + B((n - b) // 2)
            if b == 0:
                if not (max(cost, 3) <= B(n)):
                    raise AssertionError("Failed check at original line 45")
            elif b == n - 1:
                if not (cost <= Q(n - 1) + 1):
                    raise AssertionError("Failed check at original line 47")
            else:
                if not (4 * cost <= 3 * B(n)):
                    raise AssertionError("Failed check at original line 49")
    print("Scalar inequalities passed for indices 1 through 100.")


def reduced_checks():
    """Check the no-monochromatic-cut condition on all 3- to 5-vertex bases."""
    counts = []
    for n in (3, 4, 5):
        edges = list(combinations(range(n), 2))
        count = 0
        for pattern in range(1 << len(edges)):
            col = {(x, y): (pattern >> i) & 1 for i, (x, y) in enumerate(edges)}
            # Test all cuts with vertex n-1 on the complement side.
            if any(len({v for (x, y), v in col.items()
                        if ((a >> x) ^ (a >> y)) & 1}) == 1
                   for a in range(1, 1 << (n - 1))):
                continue
            count += 1
            for c in (0, 1):
                degrees = [sum(c == v and x in e for e, v in col.items())
                           for x in range(n)]
                if not (min(degrees) > 0):
                    raise AssertionError("Failed check at original line 70")
                if n == 4:
                    if not (sorted(degrees) == [1, 1, 2, 2]):
                        raise AssertionError("Failed check at original line 72")
        counts.append(count)
    if not (counts[:2] == [0, 12]):
        raise AssertionError("Failed check at original line 74")
    print("Labelled bases with no monochromatic cut on 3, 4, 5 vertices:", counts)


def join(blocks, colour):
    n = sum(map(len, blocks))
    matrix = [[-1] * n for _ in range(n)]
    groups = []
    start = 0
    for block in blocks:
        stop = start + len(block)
        groups.append(range(start, stop))
        for i, row in enumerate(block):
            matrix[start+i][start:stop] = row
        start = stop
    for i, j in combinations(range(len(groups)), 2):
        c = colour(i, j)
        for x in groups[i]:
            for y in groups[j]:
                matrix[x][y] = matrix[y][x] = c
    return matrix


def build(palette, triangles):
    """Explicit adjacency matrix for one labelled choice of triangle colours."""
    t = len(palette)
    if not (triangles <= set(palette)):
        raise AssertionError("Failed check at original line 100")
    if t == 0:
        return [[-1]]
    if t == 1:
        return [[-1, palette[0]], [palette[0], -1]]
    if t == 2 and triangles:
        # Terminal five-vertex block for an even extremal example.
        r, = triangles
        c, = set(palette) - triangles
        return [[-1 if i == j else r if (i < 3) == (j < 3) else c
                 for j in range(5)] for i in range(5)]
    if t == 3 and triangles:
        r, = triangles
        small = build(tuple(x for x in palette if x != r), set())
        return join([small, small, [[-1]]], lambda i, j: r)
    r, s = [x for x in palette if x not in triangles][:2]
    inside = tuple(x for x in palette if x != r and x != s)
    targets = sorted(triangles)
    blocks = [build(inside, set(targets[i::5])) for i in range(5)]
    return join(blocks, lambda i, j: r if j-i in (1, 4) else s)


def contains_clique(adj, k):
    """Bit-set branch search with a greedy proper-colouring upper bound."""
    def visit(rest, need):
        if need == 1:
            return bool(rest)
        if rest.bit_count() < need:
            return False
        ordered, bounds = [], []
        left = rest
        colour = 0
        while left:
            colour += 1
            available = left
            while available:
                bit = available & -available
                i = bit.bit_length() - 1
                ordered.append(i)
                bounds.append(colour)
                left ^= bit
                available &= left & ~adj[i]
        for i, bound in zip(reversed(ordered), reversed(bounds)):
            if bound < need:
                return False
            if visit(rest & adj[i], need-1):
                return True
            rest ^= 1 << i
        return False
    return visit((1 << len(adj)) - 1, k)


def graph_checks():
    # Positive/negative controls for both sizes of clique queried below.
    for n in range(1, 8):
        complete = [((1 << n) - 1) ^ (1 << i) for i in range(n)]
        for k in (3, 4, 6):
            if not (contains_clique(complete, k) == (k <= n)):
                raise AssertionError("Failed check at original line 157")
    for t in range(2, 8):
        orders = []
        for count in range(t - 1):
            target = set(range(count))
            g = build(tuple(range(t)), target)
            n = len(g)
            if not (n == B(t) + (t % 2) * count):
                raise AssertionError("Failed check at original line 164")
            orders.append(n)
            adj = [[0] * n for _ in range(t)]
            for x, y in combinations(range(n), 2):
                c = g[x][y]
                if not (0 <= c < t and g[y][x] == c):
                    raise AssertionError("Failed check at original line 169")
                adj[c][x] |= 1 << y
                adj[c][y] |= 1 << x
            # For every edge xy of colour c, any vertex z with xz and yz
            # both different from c must see x and y in the same colour.
            for x, y in combinations(range(n), 2):
                c = g[x][y]
                common = ~((1 << x) | (1 << y) | adj[c][x] | adj[c][y])
                if not (all((a[x] ^ a[y]) & common == 0 for a in adj)):
                    raise AssertionError("Failed check at original line 177")
            if not ({i for i, a in enumerate(adj) if contains_clique(a, 3)} == target):
                raise AssertionError("Failed check at original line 178")
            if not (not any(contains_clique(a, 4) for a in adj)):
                raise AssertionError("Failed check at original line 179")
            for a, b in combinations(adj, 2):
                if not (not contains_clique([x | y for x, y in zip(a, b)], 6)):
                    raise AssertionError("Failed check at original line 181")
        print(f"t={t} explicit orders by triangle-colour count: {orders}")


if __name__ == "__main__":
    scalar_checks()
    reduced_checks()
    graph_checks()
