"""Check all witnesses and the reduction to the finite list of exclusions."""
from itertools import combinations
from pathlib import Path

ROOT = Path(__file__).resolve().parent
MINIMA = (19, 19, 16, 21, 22, 21, 22, 24, 25, 26, 27, 29)
CASES = [(8, 0, 18, 0), (9, 0, 18, 0), (10, 15, 15, 0),
         (11, 16, 20, 0), (12, 18, 21, 0), (13, 19, 20, 0),
         (14, 20, 21, 0), (15, 22, 23, 0), (16, 24, 24, 0),
         (17, 25, 25, 1), (19, 28, 28, 1)]


def check(ok, detail):
    if not ok:
        raise ValueError(detail)


def decode(item):
    return tuple(ord(c) - ord("a") for c in item)


def paths(adj):
    # States are indexed by visited set and endpoint. Keep one representative.
    layer = {(1 << i, i): (i,) for i in range(len(adj))}
    for _ in range(7):
        layer = {(s | (1 << j), j): w + (j,)
                 for (s, i), w in layer.items() for j in sorted(adj[i])
                 if not s & (1 << j) and len(adj[i]) <= len(adj[j])}
    return next(iter(layer.values()), ())


def check_graphs():
    graphs = (ROOT / "examples.txt").read_text(encoding="utf-8").splitlines()
    check(len(graphs) == len(MINIMA), len(graphs))
    result = []
    cert = iter((ROOT / "paths.txt").read_text(encoding="utf-8").splitlines())
    for n, (line, m) in enumerate(zip(graphs, MINIMA), 8):
        size, count, *pairs = line.split()
        check((int(size), int(count), len(pairs)) == (n, m, m), line)
        adj = [set() for _ in range(n)]
        for pair in pairs:
            i, j = decode(pair)
            check(0 <= i < j < n and j not in adj[i], pair)
            adj[i].add(j)
            adj[j].add(i)
        check(not paths(adj), ("initial", n))
        tested = omitted = 0
        for i, j in combinations(range(n), 2):
            if j in adj[i]:
                continue
            adj[i].add(j)
            adj[j].add(i)
            pair = chr(97 + i) + chr(97 + j)
            k, target, w = next(cert).split()
            check((int(k), target) == (n, pair), (k, target))
            witness = decode(w)
            check(len(witness) == len(set(witness)) == 8, (n, pair, witness))
            check(all(0 <= v < n for v in witness), (n, pair, witness))
            steps = list(zip(witness, witness[1:]))
            check(all(v in adj[u] and len(adj[u]) <= len(adj[v]) for u, v in steps),
                  (n, pair, witness))
            omitted += int((i, j) not in steps and (j, i) not in steps)
            tested += 1
            adj[i].remove(j)
            adj[j].remove(i)
        check(tested == n*(n-1)//2 - m, n)
        result.append((n, m, tested, omitted))
    check(next(cert, None) is None, "trailing certificate data")
    print("n edges insertions certificates_omitting_edge")
    for row in result:
        print(*row)
    print("total", sum(r[2] for r in result), sum(r[3] for r in result))


def coverage():
    # Classes 1, 2, 3 mean at most two peaks, many with maximum four,
    # and many with larger maximum, respectively.
    cases = {(n, e, p) for n, lo, hi, p in CASES for e in range(lo, hi+1)}
    check(len(cases) == sum(hi-lo+1 for _, lo, hi, _ in CASES), "overlap")
    used = set()
    for n, m in enumerate(MINIMA, 8):
        for e in range(m):
            excess = 7*e-10*n
            for p in (1, 2, 3):
                if (n, e, 0) in cases:
                    used.add((n, e, 0))
                elif (n, e, p) in cases:
                    used.add((n, e, p))
                elif p == 1:
                    check(3*n-2*e >= 2, (n, e, p))
                elif p == 2:
                    check((excess < 4 and excess != 0) or
                          (n, excess) in ((17, 5), (19, 6)), (n, e, p))
                else:
                    check(excess < 7, (n, e, p))
    check(used == cases, cases-used)
    print("covered", len(cases), "order and size pairs in the enumeration")


if __name__ == "__main__":
    check_graphs()
    coverage()
