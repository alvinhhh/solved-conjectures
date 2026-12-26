"""Decide whether a nonempty finite semigroup admits a complete mapping.

Call decide(table) or pipe a JSON array of rows to python3 decide.py.
The entry in row x and column y is the integer xy, numbered from 0 to N-1.
The command prints YES or NO. Invalid tables are rejected.

The reduction to principal factors is Theorem 4.4 of arXiv:2608.25092v1.
The support flow and labelled cycle test are described in the accompanying proof.
"""

from collections import deque
import json
import sys


def _support_flow(P):
    """Return a supported integer array with row sums m and column sums n, or None."""
    n, m = len(P), len(P[0])
    source, sink = n + m, n + m + 1
    residual = [{} for _ in range(sink + 1)]

    def arc(u, v, capacity):
        residual[u][v] = capacity
        residual[v][u] = 0

    for a, row in enumerate(P):
        arc(source, a, m)
        for j, p in enumerate(row):
            if p is not None:
                arc(a, n + j, m * n)
    for j in range(m):
        arc(n + j, sink, n)

    value = 0
    while value < m * n:
        parent = {source: source}
        queue = deque([source])
        while queue and sink not in parent:
            u = queue.popleft()
            for v, capacity in residual[u].items():
                if capacity and v not in parent:
                    parent[v] = u
                    queue.append(v)
        if sink not in parent:
            return None

        path = []
        v = sink
        while v != source:
            u = parent[v]
            path.append((u, v))
            v = u
        delta = min(residual[u][v] for u, v in path)
        for u, v in path:
            residual[u][v] -= delta
            residual[v][u] += delta
        value += delta

    # Each reverse capacity records the current flow on its forward arc.
    return [[residual[n + j].get(a, 0) for j in range(m)] for a in range(n)]


def _projection(group, e, mul):
    """Return (q, pi) for a nontrivial cyclic Sylow 2-subgroup, else None."""
    q = len(group) & -len(group)  # Largest power of two dividing |G|.
    if q == 1:
        return None

    def order(x):
        power = e
        for k in range(1, len(group) + 1):
            power = mul(power, x)
            if power == e:
                return k
        raise ArithmeticError("element order exceeds group size")

    orders = {x: order(x) for x in group}
    # An element of order exactly q exists iff a Sylow 2-subgroup is cyclic.
    g = next((x for x in group if orders[x] == q), None)
    if g is None:
        return None

    # The odd-order elements form the normal odd complement (Lemma 5.3).
    # Thus pi(x) = t iff g^(-t) x has odd order. Enumerate x = g^t k.
    kernel = [x for x in group if orders[x] % 2]
    pi = {}
    power = e
    for t in range(q):
        for k in kernel:
            pi[mul(power, k)] = t
        power = mul(power, g)
    if len(kernel) * q != len(group) or set(pi) != group:
        raise ArithmeticError("invalid odd complement")
    for x in group:
        for y in group:
            if pi[mul(x, y)] != (pi[x] + pi[y]) % q:
                raise ArithmeticError("invalid cyclic projection")
    return q, pi


def _finish_order(graph):
    """Iterative depth-first search, returning vertices in order of exit."""
    seen = set()
    order = []
    for root in range(len(graph)):
        if root in seen:
            continue
        seen.add(root)
        stack = [(root, iter(graph[root]))]
        while stack:
            u, edges = stack[-1]
            for v in edges:
                if v not in seen:
                    seen.add(v)
                    stack.append((v, iter(graph[v])))
                    break
            else:
                order.append(u)
                stack.pop()
    return order


def _nonzero_cycle(P, H, q, pi):
    """Check potential differences inside each strongly connected component."""
    n, m = len(P), len(P[0])
    graph = [[] for _ in range(n + m)]
    incoming = [[] for _ in graph]

    def arc(u, v, label):
        graph[u].append(v)
        incoming[v].append((u, label))

    for a, row in enumerate(P):
        for j, p in enumerate(row):
            if p is not None:
                arc(a, n + j, pi[p])
                if H[a][j]:
                    arc(n + j, a, -pi[p])

    # Kosaraju's second pass traverses arcs backwards. On u -> v we need
    # potential[u] = potential[v] - label. Ignore arcs crossing components.
    component = {}
    potential = {}
    for root in reversed(_finish_order(graph)):
        if root in component:
            continue
        component[root] = root
        potential[root] = 0
        stack = [root]
        while stack:
            v = stack.pop()
            for u, label in incoming[v]:
                needed = (potential[v] - label) % q
                if u not in component:
                    component[u] = root
                    potential[u] = needed
                    stack.append(u)
                elif component[u] == root and potential[u] != needed:
                    return True
    return False


def _factor(table, block, right, left):
    """Test the principal factor on one J-class and a fresh zero, None."""
    def mul(x, y):
        if x is None or y is None:
            return None
        z = table[x][y]
        return z if z in block else None

    e = next((x for x in block if mul(x, x) == x), None)
    if e is None:
        # A nonregular class has only zero products in its principal factor.
        return False

    # Representatives in R_i intersect L_e and R_e intersect L_lambda.
    r_rep = {right[x]: x for x in block if left[x] == left[e]}
    l_rep = {left[x]: x for x in block if right[x] == right[e]}
    r_rep[right[e]] = l_rep[left[e]] = e
    group = {x for x in block if right[x] == right[e] and left[x] == left[e]}
    for x in group:
        if mul(e, x) != x or mul(x, e) != x:
            raise ArithmeticError("invalid identity in H_e")
        if {mul(x, y) for y in group} != group or {mul(y, x) for y in group} != group:
            raise ArithmeticError("invalid translations in H_e")

    # The coordinate (i, x, a) represents r_i x l_a.
    m, n = len(r_rep), len(l_rep)
    image = {mul(mul(ri, x), la)
             for ri in r_rep.values() for x in group for la in l_rep.values()}
    if m * n * len(group) != len(block) or image != block:
        raise ArithmeticError("invalid Rees coordinates")
    P = [[mul(la, ri) for ri in r_rep.values()] for la in l_rep.values()]
    if any(p is not None and p not in group for row in P for p in row):
        raise ArithmeticError("sandwich entry outside H_e")

    H = _support_flow(P)
    if H is None:
        return False
    if m * n % 2 == 0:
        return True
    projection = _projection(group, e, mul)
    return projection is None or _nonzero_cycle(P, H, *projection)


def decide(table):
    """Return a Boolean, raising ValueError for an invalid Cayley table."""
    try:
        table = tuple(tuple(row) for row in table)
    except TypeError as exc:
        raise ValueError("expected an array of rows") from exc
    size = len(table)
    if not size or any(len(row) != size for row in table):
        raise ValueError("expected a nonempty square table")
    if any(type(x) is not int or not 0 <= x < size for row in table for x in row):
        raise ValueError("entries must be integers from 0 to N-1")
    for row in table:
        for y, xy in enumerate(row):
            if table[xy] != tuple(row[yz] for yz in table[y]):
                raise ValueError("multiplication is not associative")

    # Green's R, L and J are equality of xS^1, S^1x and S^1xS^1 respectively.
    right = [frozenset(row) | {x} for x, row in enumerate(table)]
    left = [frozenset(col) | {x} for x, col in enumerate(zip(*table))]
    classes = {}
    for x in range(size):
        ideal = frozenset().union(*(right[y] for y in left[x]))
        classes.setdefault(ideal, set()).add(x)
    return all(_factor(table, block, right, left) for block in classes.values())


if __name__ == "__main__":
    try:
        print("YES" if decide(json.load(sys.stdin)) else "NO")
    except ValueError as error:
        sys.exit(f"Invalid input: {error}")
