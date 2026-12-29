"""Exact arithmetic checks for the weight split and the three-edge subdivision."""
from fractions import Fraction as F
from itertools import combinations


def need(condition, *context):
    if not condition:
        raise ArithmeticError(context)


def check_constants():
    low, high, delta = F("1.83"), F("2.08"), F("0.0001")
    need((128*18+32)*10000 < 24_000_001)
    need(1-delta*(1+F(7, 6)) > F(17, 18))
    need(F(1, 3)*(2+F(7, 6)-F(1, 3)) == F(17, 18))
    need(1+6*delta < F("1.001") < F("1.5")*F("0.7"))
    need(4*delta/(1-delta) < F("0.001"))
    need(1/(high-1/F("4.5")) > F("0.538"))
    need(F("1.001")/F("1.538") < F("0.651"))
    need(1/(high-1/F("3.651")) > F("0.552"))
    need(F("1.552")/F("1.001")+1/F("3.552") > low)
    need(F("0.644")*F("1.556") > F("1.001"))
    need(1/F("0.556")+1/F("3.6") < high)
    need(1/F("0.6")+F(1, 3) < high)
    need(1/high > F("0.48") and 1/(3+1/(high-F(1, 3))) > F("0.279"))
    threshold = F("0.282")

    def test(weight, q):
        z = max(q-threshold, 0)
        need(weight >= 6+30*z and weight >= min(12, 6+44*z), weight, q)

    count = 0
    table = [
        ("0.87", "0.61", F(1, 3), "0.57", [847, 1227, 3200]),
        ("0.71", "0.39", F(2, 7), "0.55", [644, 1642, 2200]),
        ("0.65", "0.282", F("0.279"), "0.54", [605, 638, 1200]),
    ]
    for length, (a1, q1, q0, a0, rounded) in enumerate(table, 1):
        need(1/(low-1/(length+F("0.48"))) < F(a1))
        need(1/(length+1/(high-1/(length+F(a1)))) < F(q1))
        test(21-5*length, F(q1))
        count += 1
        need(1/(high-q0) > F(a0))
        points = {q0, F(1, length)}
        for q in threshold, threshold+F(6, 44):
            if q0 < q < F(1, length):
                points.add(q)
        results = []
        for q in sorted(points):
            w = 2*(21-5*length)-42*(1-length*q)/(1+F(a0)*q)
            test(w, q)
            results.append(int(100*w))
            count += 1
        need(results == rounded, results, rounded)
    for d in range(3, 6):
        need(6*d+30*(low-d*threshold) >= F("42.6"))
    need(36+44*(low-6*threshold) == F("42.072"))
    need(F(6, 5)*9+14-4 == F(104, 5) and F(104, 5)/21 == F(104, 105))
    return count


def adjacency(n, edges):
    adj = [set() for _ in range(n)]
    for u, v in edges:
        need(u != v and v not in adj[u])
        adj[u].add(v)
        adj[v].add(u)
    return adj


def column(adj, target):
    # Eliminate the target, then solve the remaining first-step equations.
    rest = [x for x in range(len(adj)) if x != target]
    a = [[F(len(adj[x]) if x == y else -int(y in adj[x])) for y in rest]
         + [F(len(adj[x]))] for x in rest]
    for i, row in enumerate(a):
        need(row[i] > 0)
        a[i] = [x/row[i] for x in row]
        for j in range(len(a)):
            if i != j and (weight := a[j][i]):
                a[j] = [x-weight*y for x, y in zip(a[j], a[i])]
    result = [F(0)]*len(adj)
    for x, row in zip(rest, a):
        result[x] = row[-1]
    return result


def check_subdivision(size, edges):
    old = adjacency(size, edges)
    d = len(old[0])
    need(all(len(row) == d for row in old))
    original = [column(old, y) for y in range(size)]
    paths = [(u, size+2*j, size+2*j+1, v) for j, (u, v) in enumerate(edges)]
    n = size+2*len(paths)
    m = 3*len(paths)
    adj = adjacency(n, [(p[i], p[i+1]) for p in paths for i in range(3)])
    phi = F(0)
    for y in range(n):
        if y < size:
            h = [9*z for z in original[y]]
        else:
            u, a, b, v = paths[(y-size)//2]
            if y == b:
                u, v = v, u
            c = F(4*m, 3)-2-2*(original[v][u]+original[u][v])
            h = [6*original[u][x]+3*original[v][x]+c for x in range(size)]
        for u, a, b, v in paths:
            h.extend([(2*h[u]+h[v])/3+2-F(2*m, 3)*(2*(y == a)+(y == b)),
                      (h[u]+2*h[v])/3+2-F(2*m, 3)*((y == a)+2*(y == b))])
        need(h[y] == 0)
        for x, nb in enumerate(adj):
            need(h[x] >= 0 and len(nb)*h[x]-sum(h[z] for z in nb) == len(nb)-2*m*(x == y),
                 n, m, x, y)
        phi = max(phi, max(h))
    if d == 7:
        need(5*n == 16*(m-n))
    return n*n, phi


def examples():
    for s in (3, 4, 6, 8):
        yield s, list(combinations(range(s), 2))
    yield 10, [(x, y) for x, y in combinations(range(10), 2) if y-x not in {1, 9}]
    yield 14, [(x, y) for x in range(7) for y in range(7, 14)]
    yield 12, [(x, y) for x, y in combinations(range(12), 2) if y-x in {1, 2, 3, 6, 9, 10, 11}]


if __name__ == "__main__":
    count = check_constants()
    rows = [check_subdivision(s, e) for s, e in examples()]
    need(rows[3] == (64**2, 147))
    print("PASS for", count, "local endpoint tests and", len(rows), "subdivisions")
    print("Verified all", sum(z[0] for z in rows), "directed Laplacian equations")
    print("Largest times", ", ".join(str(z[1]) for z in rows))
