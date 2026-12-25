"""Check the sphere and torus constructions by enumerating their faces."""
from collections import defaultdict

# Each polynomial is tested below by cycling through all nonzero binary words.
MODULI = {2: 7, 3: 11, 4: 19, 5: 37, 6: 67, 7: 131, 8: 285, 9: 529}


def require(test, message):
    if not test:
        raise ValueError(message)


def field_cycle(n):
    size, poly = 1 << n, MODULI[n]
    x, order = 1, [0]
    for _ in range(size - 1):
        order.append(x)
        x <<= 1
        if x & size:
            x ^= poly
    require(x == 1 and set(order) == set(range(size)), "bad field cycle")
    return order


def construct(k, genus):
    x = field_cycle(k - 1)
    m = len(x)
    c = [a or m for a in x]
    d = [c[i - 1] ^ m for i in range(m)]
    # Integers encode labels, with the high bit denoting the last coordinate.
    rows = [0, m] + [u ^ v for u, v in zip(c, d)]
    labels = rows, c + d, d + c
    partner = {}
    if genus:
        for i, j in [(0, 2), (1, m - 1)]:
            partner[i] = partner[j] = len(rows)
            rows.append(c[i] ^ c[j] ^ m)
    white, black = [], []
    for i in range(m):
        j = (i + 1) % m
        p = i + 2
        white += [(0, m + i, i), (0, i, m + i), (p, i, i),
                  (p, m + i, m + i), (1, i, j)]
        black += [(0, m + i, m + i), (p, i, m + i),
                  (p, m + i, i), (1, i, i)]
        if i in partner:
            r = partner[i]
            other = next(z for z in partner if z != i and partner[z] == r)
            u = (other + 1) % m
            white.append((r, i, u))
            black += [(0, i, u), (r, i, j)]
        else:
            black.append((0, i, j))
    return labels, white, black


def projection(faces, a, b, c):
    pairs = {(t[a], t[b]): t[c] for t in faces}
    require(len(pairs) == len(faces), "repeated pair")
    return pairs


def check(k, genus):
    labels, white, black = construct(k, genus)
    m = 1 << (k - 1)
    require(len(white) == len(black) == 5 * m + 4 * genus, "size")
    require(set(white).isdisjoint(black), "shared face")
    for i in range(3):
        require(set(t[i] for t in white) == set(range(len(labels[i]))), "unused vertex")
        require(len(set(labels[i])) == len(labels[i]), "duplicate label")
        require(all(0 <= z < 2 * m for z in labels[i]), "label out of range")
    for r, c, s in white:
        require(labels[0][r] ^ labels[1][c] ^ labels[2][s] == 0, "embedding")
    # Test separation and build the graph of forced moves in a sub-bitrade.
    graph = defaultdict(set)
    for a, b, c in [(0, 1, 2), (1, 2, 0), (2, 0, 1)]:
        w = projection(white, a, b, c)
        z = projection(black, a, b, c)
        require(w.keys() == z.keys(), "unmatched pair")
        cycles = defaultdict(dict)
        for t in white:
            u = list(t)
            u[c] = z[t[a], t[b]]
            u = tuple(u)
            graph[t].add(u)
            graph[u].add(t)
            cycles[t[a]][t[c]] = u[c]
        for step in cycles.values():
            require(set(step) == set(step.values()), "bad permutation")
            first = v = next(iter(step))
            seen = set()
            while v not in seen:
                seen.add(v)
                v = step[v]
            require(first == v and len(seen) == len(step) >= 2, "split cycle")
    reached, todo = set(), [white[0]]
    while todo:
        f = todo.pop()
        if f not in reached:
            reached.add(f)
            todo.extend(graph[f] - reached)
    require(len(reached) == 2 * len(white), "disconnected faces")
    vertices = sum(map(len, labels))
    require(vertices - len(white) == 2 - 2 * genus, "genus")
    print(f"k={k}  genus={genus}  vertices={vertices}  size={len(white)}  passed")


if __name__ == "__main__":
    for exponent in range(3, 11):
        for surface in (0, 1):
            check(exponent, surface)
