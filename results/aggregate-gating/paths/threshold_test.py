"""Split (0,1] at every gate comparison encountered, using exact arithmetic."""
from functools import lru_cache
from fractions import Fraction as F

from collections import deque
import binary


class Family:
    """Use the same instance throughout the full threshold partition."""

    def __init__(self, k):
        self.k = k
        actions, names, self.d, w = binary.instance(k, F(1))
        self.gamma = 1 - self.d
        self.e = {j: (2 - self.d)*w(4*(j-1))/4 for j in range(1, k+1)}
        self.followers = {f"F{i}" for i in range(k)}
        self.links = {f"{label}{i}" for label in "AB" for i in range(2*k)}
        self.graph = {s: {names[t]: (-r, g) for t,r,g in row}
                      for s,row in zip(names, actions)}

    def U(self, j):
        return 1 - 4*self.k*j*self.d


def decompose(policy):
    """Peel all vertices of indegree zero. The remainder is a union of cycles."""
    degree = dict.fromkeys(policy, 0)
    for t in policy.values():
        degree[t] += 1
    leaves = deque(s for s, n in degree.items() if n == 0)
    order = []
    while leaves:
        s = leaves.popleft()
        order.append(s)
        u = policy[s]
        degree[u] -= 1
        if degree[u] == 0:
            leaves.append(u)
    rings = []
    for start in policy:
        if degree[start] == 0:
            continue
        ring, s = [], start
        while degree[s]:
            ring.append(s)
            degree[s] = 0
            s = policy[s]
        if not (s == start):
            raise AssertionError('threshold_test.py failed at check 49')
        rings.append(ring)
    return order, rings


def cycles(policy):
    # No parallel actions, so a source and target identify an action.
    return {frozenset((s, policy[s]) for s in ring)
            for ring in decompose(policy)[1]}


def evaluate(graph, policy):
    order, rings = decompose(policy)
    x = {}
    for ring in rings:
        # Compose the scalar equations backwards in cyclic order.
        c, d = F(0), F(1)
        for s in reversed(ring):
            a, b = graph[s][policy[s]]
            c, d = a + b*c, b*d
        x[ring[0]] = c/(1-d)
        order.extend(ring[1:])
    for s in reversed(order):
        u = policy[s]
        c, d = graph[s][u]
        x[s] = c+d*x[u]
    if not (all(x[s] == graph[s][u][0]+graph[s][u][1]*x[u]
               for s, u in policy.items())):
        raise AssertionError('threshold_test.py failed at check 75')
    return x


def partition(model, reverse):
    graph = model.graph
    names = tuple(sorted(graph, reverse=reverse))
    initial = tuple(next(iter(graph[s])) for s in names)

    @lru_cache(maxsize=2000)
    def compare(policy):
        p = dict(zip(names, policy))
        x = evaluate(graph, p)
        q = p.copy()
        gain = dict.fromkeys(names, 0)
        for s in names:
            for u, (c, g) in graph[s].items():
                improvement = x[s]-c-g*x[u]
                if improvement > gain[s]:
                    gain[s] = improvement
                    q[s] = u
        a = max(names, key=gain.get)
        if not gain[a]:
            return None
        new = cycles(q)-cycles(p)
        if not (len(new) <= 1):
            raise AssertionError('threshold_test.py failed at check 101')
        if not new:
            return 1, tuple(q.values()), None, False
        mass = sum(gain[s] for ring in new for s, _ in ring if p[s] != q[s])
        cutoff = mass/gain[a]
        p[a] = q[a]
        if cutoff < 1:
            if not (a in model.links or a in model.followers):
                raise AssertionError('threshold_test.py failed at check 108')
        return cutoff, tuple(q.values()), tuple(p.values()), True

    # An item describes all thresholds in (lo,hi] consistent with a prefix.
    todo = [(F(0), F(1), initial, 0, (), 0)]
    done = []
    while todo:
        lo, hi, policy, steps, stages, rejected = todo.pop()
        if not (0 <= lo < hi <= 1 and steps <= 10*model.k**3):
            raise AssertionError('threshold_test.py failed at check 116')
        row = compare(policy)
        if row is None:
            if not (len(stages) == model.k and rejected == 0):
                raise AssertionError('threshold_test.py failed at check 119')
            done.append((lo, hi, steps, stages))
            continue
        cutoff, accept, fallback, closes = row
        if lo < cutoff:
            todo.append((lo, min(hi, cutoff), accept, steps+1,
                         stages+(rejected,) if closes else stages, 0 if closes else rejected))
        if cutoff < hi:
            if not (fallback is not None):
                raise AssertionError('threshold_test.py failed at check 127')
            todo.append((max(lo, cutoff), hi, fallback, steps+1, stages, rejected+1))
    count = compare.cache_info().misses
    compare.cache_clear()
    done.sort()
    if not (done[0][0] == 0 and done[-1][1] == 1):
        raise AssertionError('threshold_test.py failed at check 132')
    if not (all(a[1] == b[0] for a, b in zip(done, done[1:]))):
        raise AssertionError('threshold_test.py failed at check 133')
    return done, count


def predicted(model):
    k, g, c = model.k, model.gamma, F(1, 100*model.k**2)
    N = k*(k+4)
    lo, out = F(0), []
    for j in range(k, 0, -1):
        q, U = model.e[j]/model.d, model.U(j-1)
        for i in range(1, k+1):
            p = 4*((i-1)//2)
            for h in range(4):
                r = 4*(i-1)+h+1
                G = g*U-c*r
                u = (i-1)*(k+4)+h
                if i % 2 == 0 and h == 3:
                    # First follower, then the last link after all followers.
                    follower = g*(2-g**(p+4)*U+c*((2*p+4)*g**(p+3)
                                                    -4*sum(g**l for l in range(p+3))))
                    if not (G < follower < G+c):
                        raise AssertionError('threshold_test.py failed at check 153')
                    hi = q/follower
                    b = (0,)*(j-1)+(u,)+(N,)*(k-j)
                    out.append((lo, hi, 4*k-3+sum(b), b))
                    lo, u = hi, u+k
                hi = q/G
                if not (lo < hi):
                    raise AssertionError('threshold_test.py failed at check 159')
                correction = int(j == k and (bool(i % 2) == (h == 3)))
                b = (0,)*(j-1)+(u,)+(N,)*(k-j)
                out.append((lo, hi, 4*k-3+sum(b)+correction, b))
                lo = hi
    out.append((lo, F(1), 4*k-3+k*N, (N,)*k))
    return out


def verify(k, reverse=False):
    model = Family(k)
    found, evaluations = partition(model, reverse)
    if not (len(found) == 1+9*k*k//2):
        raise AssertionError('threshold_test.py failed at check 171')
    if not (found == predicted(model)):
        raise AssertionError('threshold_test.py failed at check 172')
    totals = [r[2] for r in found]
    if not (totals == sorted(totals)):
        raise AssertionError('threshold_test.py failed at check 174')
    distinct = len(set(totals))
    if not (distinct == 1+(9*k*k-k)//2):
        raise AssertionError('threshold_test.py failed at check 176')
    # Closed set of all possible step counts.
    s = k + 4
    N = k*s
    L = {0, 1, 2, 3, s, s+1, s+2, s+3, 2*s-1}
    last = {0, 1, 2, 4, s+1, s+2, s+3, 2*s-1}
    wanted = {4*k-3 + i*N + b for i in range(k)
              for b in ({N} | {2*u*s + x for u in range(k//2)
                              for x in (last if i == 0 else L)})}
    if not (set(totals) == wanted):
        raise AssertionError('threshold_test.py failed at check 185')
    print("PASS k", k, "reverse", reverse, "policy evaluations", evaluations,
          "intervals", len(found), "distinct totals", distinct, flush=True)
    if k == 2 and not reverse:
        print("ordered totals", totals)
        print("per-stage rejections", [r[3] for r in found])
    return found


if __name__ == "__main__":
    if not (verify(2) == verify(2, reverse=True)):
        raise AssertionError('threshold_test.py failed at check 195')
    verify(4)
    verify(6)
    # Converting the input before any products avoids underflow in the gate.
    if not (binary.verify(2, 1e-160) == (33, 59, 29, 24, 5, 7)):
        raise AssertionError('threshold_test.py failed at check 199')
    print("Tiny-threshold regression passed.")
