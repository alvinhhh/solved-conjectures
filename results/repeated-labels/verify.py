"""Reconstruct both move-to-front graphs and check every small request."""
from itertools import combinations
from math import comb


def require(p):
    if not p:
        raise ValueError("order graph check failed")


def route(labels, chosen, x, simple):
    lower = tuple(a for a in chosen if a < x)
    upper = tuple(a for a in chosen if a > x)
    rest = tuple(a for a in labels if a != x)
    if simple and lower == (1,):
        rest = (rest[1], rest[0]) + rest[2:]
    word = (x,) + lower + ((x,) if lower else ()) + upper
    return rest + (x,), word


def check(d, simple):
    labels = tuple(range(1, d + 1))
    edges = set()
    requests = returns = 0
    for m in range(1, d + 1):
        for chosen in combinations(labels, m):
            for x in chosen:
                v, w = route(labels, chosen, x, simple)
                require(tuple(sorted(v)) == labels)
                require(set(w) == set(chosen) and w[0] == x)
                require(len(set(w[1:])) == len(w) - 1 and len(w) <= m + 1)
                visited = {v}
                for a in w:
                    j = v.index(a)
                    require(j > 0)
                    edges.add((v, a))
                    v = (v[j],) + v[:j] + v[j + 1:]
                    returns += int(v in visited)
                    visited.add(v)
                require(not simple or len(visited) == len(w) + 1)
                require(v == tuple(reversed(chosen)) + tuple(a for a in labels if a not in chosen))
                requests += 1
    require(requests == d * 2**(d - 1))
    require(len(edges) <= (5 * 2**(d - 1) + d - 5 if simple else 3 * 2**d - 3))
    require((returns == 0) == simple)
    return requests, len(edges), returns


def main():
    total = 0
    for d in range(3, 13):
        walk = check(d, False)
        path = check(d, True)
        print(d, "walk", walk, "simple", path)
        total += path[0]
    print("requirements per construction", total)
    for d, m, cap in [(153, 77, 5 * 2**152 + 153 - 5), (224, 113, 3 * 2**224)]:
        threshold = comb(d, m) * ((m + 1) // 2)
        require(cap < threshold)
        print(d, cap, "<", threshold)


if __name__ == "__main__":
    main()
