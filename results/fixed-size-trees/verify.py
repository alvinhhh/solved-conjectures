"""Linear-time play length and exhaustive cross-check on unlabelled trees."""
from functools import cache
from itertools import combinations


def length(adj, size):
    if size < 1:
        raise ValueError("Move size must be positive")
    if not adj:
        return 0
    parent = {0: -1}
    order = [0]
    for u in order:
        for v in adj[u]:
            if v != parent[u]:
                parent[v] = u
                order.append(v)
    # Each message records the order still attached after pruning one side.
    msg = {}
    for u in reversed(order[1:]):
        s = 1 + sum(msg[v,u] for v in adj[u] if v != parent[u])
        msg[u,parent[u]] = 0 if s == size else s
    best = 0
    for u in order:
        total = 1 + sum(msg[v,u] for v in adj[u])
        best = max(best, (len(adj)-total)//size + int(total == size))
        for v in adj[u]:
            if v != parent[u]:
                s = total - msg[v,u]
                msg[u,v] = 0 if s == size else s
    return best


def canonical(adj):
    def rooted(u, par):
        return '(' + ''.join(sorted(rooted(v,u) for v in adj[u] if v != par)) + ')'
    return min(rooted(u, -1) for u in range(len(adj)))


def augment(adj, u):
    new = [neighbors[:] for neighbors in adj]
    new[u].append(len(adj))
    new.append([u])
    return new


def exhaustive(adj, size):
    @cache
    def connected(S):
        if not S:
            return True
        todo = [next(iter(S))]
        seen = set(todo)
        for u in todo:
            for v in adj[u]:
                if v in S and v not in seen:
                    seen.add(v)
                    todo.append(v)
        return len(seen) == len(S)

    @cache
    def plays(S):
        lengths = set()
        for removed in combinations(S, size):
            R = frozenset(removed)
            if connected(R) and connected(S-R):
                lengths.update(i+1 for i in plays(S-R))
        return lengths or {0}

    return plays(frozenset(range(len(adj))))


if __name__ == '__main__':
    trees = {'()': [[]]}
    tests = 0
    for n in range(1, 11):
        print(n, "vertices,", len(trees), "trees")
        larger = {}
        for adj in trees.values():
            for size in range(1, n+2):
                results = exhaustive(adj, size)
                if results != {length(adj, size)}:
                    raise ArithmeticError(adj, size, results)
                tests += 1
            if n < 10:
                for u in range(n):
                    nxt = augment(adj, u)
                    larger[canonical(nxt)] = nxt
        trees = larger
    print("Verified", tests, "tree and move-size pairs")
