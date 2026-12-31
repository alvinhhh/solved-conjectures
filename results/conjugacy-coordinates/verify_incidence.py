"""Check the induced incidence construction directly from multiplication."""

from itertools import product


def check(ok, *context):
    if not ok:
        raise ValueError(context)


def verify(r, d, mask):
    edges = {(i, j) for i in range(r) for j in range(d)
             if mask & (1 << (d * i + j))}
    # A labels 0, q, 1, then the d elements in between q and 1.
    # B labels 0, 1, y, then consecutive pairs x_i and z_i.
    def meet(a, b):
        if a == b or b == 2 or a == 0:
            return a
        if a == 2 or b == 0:
            return b
        return 1

    def mul(x, y):
        if x == 1:
            return y
        if y == 1:
            return x
        return x + 1 if x >= 3 and x % 2 and y == 2 else 0

    points = [(a, x) for a in range(3 + d) for x in range(3 + 2 * r)
              if a < 2 or x < 3 or ((x - 3) // 2, a - 3) in edges]
    n = len(points)
    check(n == 9 + 4 * r + 3 * d + 2 * len(edges), "size")
    ids = {x: i for i, x in enumerate(points)}
    m = [[ids[meet(a, b), mul(x, y)] for b, y in points] for a, x in points]
    S = range(n)
    zero, unit = ids[0, 0], ids[2, 1]
    check(all(m[a][unit] == a == m[unit][a] and m[a][zero] == zero == m[zero][a]
              and m[m[a][a]][a] == m[a][a] for a in S), "classes of powers")
    check(all(m[m[a][b]][c] == m[a][m[b][c]]
              for a in S for b in S for c in S), "associativity")

    # Recover the classes from the standalone table. First, the two
    # directed admissible intertwining searches for c-conjugacy.
    left = [{row[a] for row in m} - {zero} for a in S]
    allowed = [[u for u in S if all(m[w][u] != zero for w in left[a])]
               for a in S]
    arrow = [[any(m[a][u] == m[u][b] for u in allowed[a]) for b in S] for a in S]
    c = {(a, b) for a in S for b in S if arrow[a][b] and arrow[b][a]}

    # The two product identities in the trace test narrow the search to
    # witnesses g,h with gh=a^2 and hg=b^2. Use the same swaps for P.
    swaps = {}
    for g in S:
        for h in S:
            swaps.setdefault((m[g][h], m[h][g]), []).append((g, h))
    t = {(a, b) for a in S for b in S
         if any(m[a][g] == m[g][b] and m[b][h] == m[h][a]
                for g, h in swaps.get((m[a][a], m[b][b]), ()))}
    adj = [{b for b in S if (a, b) in swaps} for a in S]
    p = set()
    for a in S:
        todo = [a]
        while todo:
            b = todo.pop()
            if (a, b) not in p:
                p.add((a, b))
                todo.extend(adj[b])

    labels = [[(a != 0, b) for a, b in points],
              [(a, 0 if b >= 4 and b % 2 == 0 else b) for a, b in points],
              [(a, b == 1) for a, b in points]]
    for rel, label in zip((c, p, t), labels):
        check(rel == {(a, b) for a in S for b in S if label[a] == label[b]},
              "classes", r, d, mask)
        graph = {(label[a], label[b], label[m[a][b]]) for a in S for b in S}
        check(len(graph) == len(set(label)) ** 2, "quotient multiplication", r, d, mask)
    for rel in (p, t):
        check((c & rel) == {(x, x) for x in S}, "intersection")
        for i in range(r):
            for j in range(d):
                row = ids[1, 4 + 2 * i]
                col = ids[3 + j, 0]
                actual = {points[x] for x in S if (row, x) in c and (col, x) in rel}
                expected = {(3 + j, 4 + 2 * i)} if (i, j) in edges else set()
                check(actual == expected, "prescribed incidence", r, d, mask, i, j)
    return n


def main():
    graphs = cells = largest = 0
    for r, d in product(range(4), repeat=2):
        if r * d > 6:
            continue
        for mask in range(1 << (r * d)):
            n = verify(r, d, mask)
            largest = max(largest, n)
            graphs += 1
            cells += 2 * r * d
    print(f"PASS graphs={graphs} order_max={largest} selected_intersections={cells}")


if __name__ == "__main__":
    main()
