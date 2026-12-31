"""Compare exact-length interpolation with direct factor ladders."""

from collections import defaultdict
from functools import lru_cache
from itertools import product


def require(ok, *details):
    if not ok:
        raise ArithmeticError(details)


@lru_cache(maxsize=4096)
def mul(f, g):
    return tuple(g[i] for i in f)


def identity(f):
    return tuple(range(len(f)))


def power(f, i):
    t = identity(f)
    for _ in range(i):
        t = mul(t, f)
    return t


def maps(e):
    return [f for f in product(range(len(e)), repeat=len(e)) if mul(e, f) == mul(f, e)]


def edges(monoid):
    graph = defaultdict(list)
    for u, v in product(monoid, repeat=2):
        graph[mul(u, v)].append((mul(v, u), u, v))
    return graph


def direct(graph, m):
    """Keep precisely the endpoints and composites of actual paths."""
    states = {(a, a, identity(a), identity(a)) for a in graph}
    for _ in range(m):
        states = {(a, c, mul(g, u), mul(v, h))
                  for a, b, g, h in states for c, u, v in graph[b]}
    return states


@lru_cache(maxsize=12)
def root_ladders(q, m):
    graph = edges(maps(tuple(range(q))))
    ladders = defaultdict(list)

    def follow(a, b, g, h, steps):
        if len(steps) == m:
            ladders[a, b, g, h].append(steps)
        else:
            for c, u, v in graph[b]:
                follow(a, c, mul(g, u), mul(v, h), steps + [(u, v)])

    for a in graph:
        follow(a, a, identity(a), identity(a), [])
    return ladders


def endpoints(steps, q):
    left = right = tuple(range(q))
    for u, v in steps:
        left, right = mul(left, u), mul(v, right)
    return left, right


def fits(e, a, b, g, h, steps):
    q = len(set(e))
    for i in range(1, len(steps)):
        l, back = endpoints(steps[:i], q)
        fwd, p = endpoints(steps[i:], q)
        rooms = [{(back[r], fwd[r])} for r in range(q)]
        ai = power(a, i)
        bj = power(b, len(steps) - i)
        for x, root in enumerate(e):
            rooms[l[root]].add((ai[x], g[x]))
            rooms[p[root]].add((h[x], bj[x]))
        if any(len(s) > e.count(r) for r, s in enumerate(rooms)):
            return False
    return True


def predicted(e, m, a, b, g, h):
    q = len(set(e))
    key = tuple(f[:q] for f in (a, b, g, h))
    return any(fits(e, a, b, g, h, steps) for steps in root_ladders(q, m).get(key, ()))


def all_lags(monoid, m):
    powers = {a: power(a, m) for a in monoid}
    for a, b in product(monoid, repeat=2):
        forward = [g for g in monoid if mul(a, g) == mul(g, b)]
        backward = [h for h in monoid if mul(b, h) == mul(h, a)]
        for g, h in product(forward, backward):
            if mul(g, h) == powers[a] and mul(h, g) == powers[b]:
                yield a, b, g, h


def exhaustive():
    yes = no = 0
    for e in [(0,), (0, 0), (0, 1), (0, 0, 0), (0, 1, 0),
              (0, 1, 0, 1), (0, 1, 0, 0)]:
        monoid = maps(e)
        graph = edges(monoid)
        for m in (1, 2, 3):
            actual = direct(graph, m)
            total = passed = 0
            for state in all_lags(monoid, m):
                total += 1
                answer = predicted(e, m, *state)
                require(answer == (state in actual), e, m, state)
                passed += int(answer)
            require(passed == len(actual), e, m, passed, len(actual))
            print(e, "lag", m, "tuples", total, "realized", passed)
            yes += passed
            no += total - passed
    print("Total lag tuples", yes + no, "realized", yes, "obstructed", no)


def split_example():
    # Relabel the seven-point array by 0,2,3,4,5,6,7, then add a second
    # fibre with root 1 and two other points. The roots come first.
    e = (0, 1, 0, 0, 0, 0, 0, 0, 1, 1)

    def row(t):
        return (0, 1, 0, 0, *(0 if x == 0 else x + 1 for x in t), 1, 1)

    a = row((0, 0, 1, 1))
    g = row((1, 2, 0, 1))
    h = row((1, 2, 2, 2))
    b = row((2, 0, 1, 2))
    for f, k in product((a, b, g, h), repeat=2):
        require(mul(f, k) == e and mul(f, e) == mul(e, f), f, k)
    ordinary = set(zip(a, g)) | set(zip(h, b))
    require(len(ordinary) == len(e), ordinary)
    require(not predicted(e, 2, a, b, g, h), "the prescribed pair cannot fit")
    v = (0, 1, 2, 3, 0, 0, 0, 0, 1, 1)
    require(mul(v, e) == mul(e, v) and all(
        mul(f, v) == f and mul(v, f) == e for f in (a, b)), "alternative path")
    print("Ten points: ordinary room 10, required in one fibre 9, largest 7.")
    print("Other composites work in two steps via the projection.")


if __name__ == "__main__":
    exhaustive()
    split_example()
