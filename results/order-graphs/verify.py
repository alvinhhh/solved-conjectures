"""Construct and test complete order graphs. Standard library, Python 3.9+."""
from itertools import combinations
from math import comb


def require(ok, value):
    if not ok:
        raise ValueError(value)


def move(p, a):
    return (a,) + tuple(x for x in p if x != a)


def chains(size):
    rows = [[frozenset()]]
    for a in range(size):
        new = []
        for c in rows:
            new.append(c + [c[-1] | {a}])
            if len(c) > 1:
                new.append([s | {a} for s in c[:-1]])
        rows = new
    return rows


def build(d):
    universe = frozenset(range(d))
    r = d.bit_length()-1
    D = d-r
    tail = tuple(range(D, d))
    core = frozenset(range(D))
    rows = chains(D)
    require(len(rows) == comb(D, D//2), D)
    graph = set()
    simple = set()
    prefixes = set()
    for chain in rows:
        B = chain[0]
        pi = tuple(sorted(B)) + tuple(next(iter(b-a)) for a, b in zip(chain, chain[1:]))
        pi += tuple(sorted(core-chain[-1]))
        require(len(B) + len(chain[-1]) == D, chain)
        for s in chain:
            require(s == frozenset(pi[:len(s)]) and s not in prefixes, s)
            prefixes.add(s)
        path = [pi[1::-1]+pi[2:]+tail]
        for a in reversed(pi):
            graph.add((path[-1], a))
            path.append(move(path[-1], a))
        require(path[-1] == pi+tail, path[-1])
        for amount in range(r+1):
            for order in combinations(tail, amount):
                R = frozenset(order)
                branch = []
                v = path[-1]
                for a in order:
                    graph.add((v, a))
                    v = move(v, a)
                    branch.append(v)
                for a in universe-B-R:
                    if v[0] != a:
                        graph.add((v, a))
                for s in chain:
                    if not s and not R:
                        continue
                    start = path[D-len(s):] + branch
                    for x in universe-s-R:
                        witness = start + [move(v, x)]
                        require(len(set(witness)) == len(witness), witness)
                        require((v, x) in graph, (v, x))
                        simple.add((s | R, x))
    require(len(prefixes) == 1 << D, prefixes)
    simple.update((frozenset(), x) for _, x in graph)
    require(len(simple) == d * 2**(d-1), len(simple))
    bound = D*len(rows) + 2**(r-1)*((D-1+2*r)*len(rows)+2**D)
    require(len(graph) <= bound, len(graph))
    return graph, bound


def check(d, graph):
    # Reconstruct all distinct-label suffixes from edges alone.
    # Every suffix of a given length ending at v has label set v[:length].
    full = frozenset(range(d))
    for v, x in graph:
        require(len(v) == d and set(v) == full and x in full and v[0] != x, (v,x))
    heads = {v for v, _ in graph}
    for k in range(d):
        served = set()
        nxt = set()
        for v, x in graph:
            if v in heads and x not in v[:k]:
                served.add((frozenset(v[:k]), x))
                nxt.add(move(v, x))
        if len(served) != (d-k)*comb(d,k):
            return False
        heads = nxt
    return True


if __name__ == "__main__":
    print("dimension, lower bound, distinct edges, upper bound, requirements")
    for dim in range(5, 14):
        edges, upper = build(dim)
        lower = dim*comb(dim-1, (dim-1)//2)
        require(check(dim, edges) and lower <= len(edges), dim)
        require(not check(dim, {(v,a) for v,a in edges if a != 0}), dim)
        print(dim, lower, len(edges), upper, dim*2**(dim-1))
