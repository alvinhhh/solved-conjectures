"""Check the 40-vertex certificate by integer Gram identities and a clique cover."""
from itertools import combinations, product
from pathlib import Path


def require(condition, message):
    if not condition:
        raise ValueError(message)


def check(path):
    vertices = range(40)
    pairs = [tuple(map(int, line.split())) for line in path.read_text().splitlines()]
    edges = set(pairs)
    require(len(edges) == len(pairs) == 160, "edge count or duplicate edge")
    require(all(0 <= x < y < 40 for x, y in pairs), "edge order or vertex label")
    neighbors = [set() for _ in vertices]
    for x, y in pairs:
        neighbors[x].add(y)
        neighbors[y].add(x)
    reached = {0}
    pending = [0]
    while pending:
        x = pending.pop()
        for y in neighbors[x] - reached:
            reached.add(y)
            pending.append(y)
    require(len(reached) == 40 and sum(map(len, neighbors)) == 8 * 40, "graph data")

    # Partition the cells by column minus row, then take each complete block.
    cliques = [set(range(i, i + 8)) for i in (16, 24, 32)]
    cover = [{4 * r + (r + k) % 4 for r in range(4)} for k in range(4)] + cliques
    require(set.union(*cover) == set(vertices), "clique cover misses a vertex")
    require(all(y in neighbors[x] for c in cover for x, y in combinations(c, 2)),
            "cover contains a nonedge")
    independent = [4, 5, 6, 7, 17, 25, 33]
    require(all(y not in neighbors[x] for x, y in combinations(independent, 2)),
            "independent set contains an edge")
    require(len(set(independent)) == len(cover) == 7, "independence number")

    # The columns of G have Gram matrix 2K. Repeated rows encode weight two.
    grid = [int(i < 16) for i in vertices]
    G = [grid] + [[int(i in c) for i in vertices] for c in cliques for _ in range(2)]
    # The columns of R have Gram matrix 16(L - 8I + K).
    R = [[4 * int(i < 16 and f(i) == k) - grid[i] for i in vertices]
         for f in (lambda i: i // 4, lambda i: i % 4) for k in range(4)]
    for x, y in ((0, 16), (16, 24), (24, 32), (32, 0)):
        R.append([4 * ((i == x) - (i == y)) for i in vertices])

    def gram(rows, i, j):
        return sum(row[i] * row[j] for row in rows)

    trace2 = sum(gram(G, i, i) for i in vertices)
    require(trace2 == 64, "trace of 2K")
    for i, j in product(vertices, repeat=2):
        centered = (len(neighbors[i]) - 8) * (i == j) - (j in neighbors[i])
        require(16 * centered + 8 * gram(G, i, j) == gram(R, i, j),
                f"Gram identity at {(i, j)}")
    require(trace2 < 2 * (40 - len(cover)), "strict inequality")
    print("Connected, 160 edges, alpha = 7. All 1600 Gram identities hold.")
    print("LE <= 2 trace(K) = 64 < 66.")


if __name__ == "__main__":
    check(Path(__file__).with_name("witness40.edges"))
