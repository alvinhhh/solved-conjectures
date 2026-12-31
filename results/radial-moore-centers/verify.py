"""Check the degree-seven witness by expanding every ball of radius three."""

from itertools import product


def check(condition, description):
    if not condition:
        raise ValueError(description)


def graph():
    vertices = {f"{part}{i}{j}" for part, i, j in product("AB", range(5), range(5))}
    edges = set()

    def join(x, y):
        pair = frozenset((x, y))
        check(pair <= vertices and len(pair) == 2 and pair not in edges, pair)
        edges.add(pair)

    for i, j in product(range(5), repeat=2):
        join(f"A{i}{j}", f"A{i}{(j+1)%5}")
        join(f"B{i}{j}", f"B{i}{(j+2)%5}")
        for k in range(5):
            join(f"A{i}{j}", f"B{k}{(j+i*k)%5}")
    edges.remove(frozenset(("A00", "A01")))
    edges.remove(frozenset(("A03", "B13")))
    join("A00", "A03")
    join("A01", "B13")
    adjacent = {x: set() for x in vertices}
    for x, y in edges:
        adjacent[x].add(y)
        adjacent[y].add(x)
    check(len(vertices) == 50 and all(len(adjacent[x]) == 7 for x in vertices), "degrees")
    return adjacent


def verify():
    adjacent = graph()
    noncenters = set()
    for start in adjacent:
        ball = {start}
        for radius in range(1, 4):
            ball = ball.union(*(adjacent[x] for x in ball))
            if radius == 2 and len(ball) < 50:
                noncenters.add(start)
        check(len(ball) == 50, start)
    expected = set(
        "A00 A01 A03 A04 A12 A21 A30 A44 B00 B01 B03 B11 B13 B20 B21 B23 "
        "B30 B31 B33 B40 B41 B43".split()
    )
    check(noncenters == expected and len(noncenters) == 22, sorted(noncenters))
    print("50 vertices, degree 7, radius 2, diameter 3, 28 centers")


if __name__ == "__main__":
    verify()
