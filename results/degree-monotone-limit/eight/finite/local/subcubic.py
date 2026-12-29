"""Check necessary conditions on connected cubic subgraphs of order at most 8."""
from itertools import combinations, combinations_with_replacement


def realizations(degrees):
    """Enumerate simple graphs with this ordered degree sequence."""
    n = len(degrees)
    rem = list(degrees)
    adj = [set() for _ in degrees]

    def solve(i):
        if i == n:
            yield adj
            return
        choices = [j for j in range(i + 1, n) if rem[j]]
        for group in combinations(choices, rem[i]):
            for j in group:
                adj[i].add(j)
                adj[j].add(i)
                rem[j] -= 1
            yield from solve(i + 1)
            for j in group:
                adj[i].remove(j)
                adj[j].remove(i)
                rem[j] += 1

    yield from solve(0)


def connected(adj):
    seen = {0}
    todo = [0]
    while todo:
        for v in adj[todo.pop()] - seen:
            seen.add(v)
            todo.append(v)
    return len(seen) == len(adj)


def passes(adj):
    """Allow any missing prefix of up to two lows at a vertex with spare degree."""
    vertices = set(range(len(adj)))
    for u, v in combinations(vertices, 2):
        if v in adj[u]:
            continue

        def possible(end, avoid):
            # Search backward from the requested endpoint.
            stack = [(end, {end})]
            while stack:
                w, used = stack.pop()
                if len(used) >= 5 and adj[end] <= used:
                    if len(used) == 7 or len(adj[w]) < 3:
                        return True
                if len(used) < 7:
                    for z in adj[w] - used - {avoid}:
                        stack.append((z, used | {z}))
            return False

        if not (possible(u, v) or possible(v, u)):
            return False

    # A path entirely in this subgraph also cannot have order eight.
    if len(adj) == 8:
        stack = [(u, {u}) for u in vertices]
        while stack:
            w, used = stack.pop()
            if len(used) == 8:
                return False
            for z in adj[w] - used:
                stack.append((z, used | {z}))
    return True


for n in range(1, 9):
    checked = accepted = 0
    # Some isomorphic repetitions remain among equal-degree vertices.
    for degrees in combinations_with_replacement([0] if n == 1 else [1, 2, 3], n):
        if sum(degrees) % 2 or sum(degrees) < 2 * (n - 1):
            continue
        for adj in realizations(degrees):
            if not connected(adj):
                continue
            checked += 1
            if passes(adj):
                accepted += 1
                if any(d != n - 1 for d in degrees):
                    raise RuntimeError(('noncomplete survivor', adj))
    if not checked or accepted != int(n <= 4):
        raise RuntimeError((n, checked, accepted))
    print(n, checked, accepted)
