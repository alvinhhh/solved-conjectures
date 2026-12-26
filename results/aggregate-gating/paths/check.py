"""Exact checks for aggregate-gated Howard iterations on the path examples."""
from fractions import Fraction as F


def orbits(policy):
    cycles, seen = set(), set()
    for i in range(len(policy)):
        path = []
        while i not in seen:
            seen.add(i)
            path.append(i)
            i = policy[i][0]
        if i in path:
            cycles.add(frozenset((s, policy[s]) for s in path[path.index(i):]))
    return cycles


def values(policy):
    result = {}
    for i in range(len(policy)):
        path = []
        while i not in result and i not in path:
            path.append(i)
            i = policy[i][0]
        if i not in result:
            total, weight = F(0), F(1)
            for u in path[path.index(i):]:
                _, reward, discount = policy[u]
                total += weight * reward
                weight *= discount
            result[i] = total / (1 - weight)
        for u in reversed(path):
            j, reward, discount = policy[u]
            result[u] = reward + discount * result[j]
    return [result[i] for i in range(len(policy))]


def run(actions, theta, cap, rule="gated"):
    theta = F(theta)
    policy = [acts[0] for acts in actions]
    trace = []
    while True:
        v = values(policy)
        def gain(i, edge):
            j, reward, discount = edge
            return reward + discount * v[j] - v[i]
        if trace:
            if not (all(x >= y for x, y in zip(v, trace[-1][-1]))):
                raise AssertionError('check.py failed at check 48')
        proposal = policy[:]
        gains = [F(0)]*len(policy)
        for i, acts in enumerate(actions):
            for e in acts:
                improvement = gain(i, e)
                if e == policy[i]:
                    if not (improvement == 0):
                        raise AssertionError('check.py failed at check 55')
                if improvement > gains[i]:
                    gains[i], proposal[i] = improvement, e
        anchor = max(range(len(policy)), key=gains.__getitem__)
        delta = gains[anchor]
        if delta == 0:
            return trace, v
        if not (len(trace) < cap):
            raise AssertionError('check.py failed at check 62')
        old = orbits(policy)
        new = orbits(proposal) - old
        mass = sum(gains[i] for cycle in new for i, _ in cycle)
        if rule == "anchored":
            chosen = policy[:]
            chosen[anchor] = proposal[anchor]
            for i in sorted(range(len(policy)), key=lambda i: -gains[i]):
                if i == anchor or not gains[i]:
                    continue
                candidate = chosen[:]
                candidate[i] = proposal[i]
                if all(any(s == anchor for s, _ in cycle)
                       for cycle in orbits(candidate) - old):
                    chosen = candidate
            full = chosen == proposal
        else:
            if not (rule in ("gated", "howard")):
                raise AssertionError('check.py failed at check 79')
            full = rule == "howard" or not new or mass >= theta * delta
            chosen = proposal[:] if full else policy[:]
            chosen[anchor] = proposal[anchor]
        executed = orbits(chosen) - old
        trace.append((anchor, full, new, executed, delta, mass, policy, v))
        policy = chosen


def quadratic(k, theta):
    theta = F(theta)
    if not (k >= 2 and k % 2 == 0):
        raise AssertionError('check.py failed at check 90')
    gamma = 1 - F(1, 8*(k+1))
    s = F(1, 4**(k+1))
    eps = theta * (1-gamma) * gamma * s / 2
    rows = [[(0, 0, gamma)], [(0, 0, gamma), (0, s, gamma)],
            [(1, 0, gamma), (2, eps, gamma)]]
    heads = [3, 3+k]
    for side in range(2):
        for j in range(k):
            i = 2*(j//2) + 1 + side
            inc = F(5, 2*4**i) / gamma**j
            bonus = int(side == 1 and j == 0)
            u = heads[side] + j + 1 if j+1 < k else 1
            rows.append([(u, bonus, gamma), (u, bonus + inc, gamma)])
    rows.extend([[(heads[1], 0, gamma), (heads[0], 0, gamma)] for _ in range(k)])
    if not (len(rows) == 3*k+3 and sum(map(len, rows)) == 6*k+5):
        raise AssertionError('check.py failed at check 105')
    trace, final = run(rows, theta, (k+1)**2)
    if not (len(trace) == (k+1)**2):
        raise AssertionError('check.py failed at check 107')
    for _, full, proposed, created, delta, mass, _, _ in trace:
        if not (not full and not created and proposed == {frozenset([(2, rows[2][1])])}):
            raise AssertionError('check.py failed at check 109')
        if not (mass == eps < theta * s <= theta * delta):
            raise AssertionError('check.py failed at check 110')
    if not (trace[-1][0] == 1 and final[2] == gamma * s):
        raise AssertionError('check.py failed at check 111')
    for i in range(k):
        block = trace[i*(k+2):(i+1)*(k+2)]
        start = heads[i%2] + 2*(i//2)
        if not ({step[0] for step in block[:2]} == {start, start+1}):
            raise AssertionError('check.py failed at check 115')
        if not ({step[0] for step in block[2:]} == set(range(3+2*k, 3+3*k))):
            raise AssertionError('check.py failed at check 116')
        if not (all(step[4] == gamma * F(1, 4**(i+1)) for step in block[2:])):
            raise AssertionError('check.py failed at check 117')
    return len(trace)


def chain(n):
    gamma = F(1, 2)
    rows = [[(0, 0, gamma)]] + [
        [(i, 0, gamma), (i-1, int(i == 1), gamma)] for i in range(1, n)]
    trace, _ = run(rows, F(1), n-1)
    if not ([x[0] for x in trace] == list(range(1, n))):
        raise AssertionError('check.py failed at check 126')
    if not (all(full and not proposed and not executed
               for _, full, proposed, executed, *_ in trace)):
        raise AssertionError('check.py failed at check 127')
    return len(trace)



def stage_check(trace, endpoint_policy, endpoint_values):
    """Check the finite inequalities on an actual no-new-cycle segment."""
    if not trace:
        return
    n = len(endpoint_policy)
    start = trace[0][7]
    used = set((i, edge) for row in trace for i, edge in enumerate(row[6]))
    used.update(enumerate(endpoint_policy))
    def loss(i, edge):
        j, reward, gamma = edge
        return endpoint_values[i] - reward - gamma*endpoint_values[j]
    Q = [loss(i, e) for i, e in used if loss(i, e) > 0]
    absolute = [abs(loss(i, e)) for i, e in used if loss(i, e)]
    for cycle in orbits(trace[0][6]):
        gaps = [endpoint_values[i]-start[i] for i, _ in cycle]
        if max(gaps):
            Q.append(max(gaps))
        absolute.extend(gap for gap in gaps if gap)
    if not (len(Q) <= min(len(used), 2*(len(used)-n)) and len(absolute) <= len(used)):
        raise AssertionError('check.py failed at check 151')
    depth = []
    for i in range(n):
        length = 0
        while start[i] != endpoint_values[i]:
            i, _, gamma = endpoint_policy[i]
            length += 1
            if not (length < n):
                raise AssertionError('check.py failed at check 158')
            if gamma == 0:
                break
        depth.append(length)
    D = max(depth)
    count, weighted = 0, F(0)
    for t, row in enumerate(trace):
        _, full, _, created, delta, _, policy, v = row
        if not (not created):
            raise AssertionError('check.py failed at check 166')
        h = [end-now for end, now in zip(endpoint_values, v)]
        H, G = max(h), sum(h)
        if not (all(h[i] == 0 for i in range(n) if depth[i] <= count)):
            raise AssertionError('check.py failed at check 169')
        if not (0 < H <= D*delta and H <= sum(q for q in Q if q <= H)):
            raise AssertionError('check.py failed at check 170')
        count += int(full)
        after = trace[t+1][7] if t+1 < len(trace) else endpoint_values
        L = sum(after) - sum(v)
        if not (L >= delta):
            raise AssertionError('check.py failed at check 174')
        weighted += L/H
        cyclic = {s for c in orbits(policy) for s, _ in c}
        clipped = sum(min(delta, h[i] if i in cyclic else abs(h[i]-h[e[0]]))
                      for i, e in enumerate(policy))
        if not (clipped >= H):
            raise AssertionError('check.py failed at check 179')
        p = sum(i not in cyclic and (1-e[2])*2*n > 1 for i, e in enumerate(policy))
        if not (H/(2*delta) <= p + sum(min(F(1), D*q/H) for q in absolute if q <= H)):
            raise AssertionError('check.py failed at check 181')
    if not (count <= D and weighted <= n*len(Q) and len(trace) <= n*D*len(Q)):
        raise AssertionError('check.py failed at check 182')


def mixed():
    g, eps = F(3, 4), F(1, 100)
    zero = (0, 0, g)
    rows = [[zero], [zero, (0, 1, g)], [zero, (1, 0, g)],
            [zero, (2, 2*eps, g), (3, eps, g)], [zero, (2, 0, g)]]
    trace, final = run(rows, F(1), 4)
    if not ([row[1] for row in trace] == [True, False, True]):
        raise AssertionError('check.py failed at check 191')
    if not (trace[1][2] and not any(row[3] for row in trace)):
        raise AssertionError('check.py failed at check 192')
    stage_check(trace, [row[-1] if i != 3 else row[1]
                        for i, row in enumerate(rows)], final)

    # A failed proposal whose chosen single switch does close a different cycle.
    rows = [[zero], [zero, (2, 1, g)], [(1, 0, g), (0, F(1, 2), g)],
            [zero, (3, eps, g)]]
    trace, _ = run(rows, F(1), 4)
    anchor, full, new, executed, delta, mass, *_ = trace[0]
    if not (anchor == 1 and not full and new and executed and not new & executed):
        raise AssertionError('check.py failed at check 201')
    if not (delta == 1 and mass == eps):
        raise AssertionError('check.py failed at check 202')


def finite_checks():
    from random import Random
    rng = Random(261219503)
    discounts = [F(0), F(1, 3), F(3, 4), F(31, 32), F(63, 64)]
    stages = 0
    for example in range(96):
        n = 3 + example % 4
        rows = [[(rng.randrange(n), rng.randrange(-4, 5),
                  rng.choice(discounts if example%2 else discounts[-2:]))
                 for _ in range(3)] for _ in range(n)]
        trace, final = run(rows, F(1, 2), 3**n)
        policy = [acts[0] for acts in rows]
        a = 0
        for t, row in enumerate(trace):
            if not (row[6] == policy):
                raise AssertionError('check.py failed at check 219')
            if row[3]:
                stage_check(trace[a:t], policy, row[7])
                stages += int(a < t)
                a = t+1
            for i, acts in enumerate(rows):
                if i == row[0] or row[1]:
                    policy[i] = max([policy[i], *acts],
                                    key=lambda e: e[1]+e[2]*row[7][e[0]])
        stage_check(trace[a:], policy, final)
        stages += int(a < len(trace))
    return stages


if __name__ == "__main__":
    mixed()
    print("small no-new-cycle stages checked", finite_checks())
    for n in [2, 5, 11]:
        print("full", n, chain(n))
    for theta in (F(1), F(1, 7)):
        for k in (2, 4, 6, 8):
            print("fallback", theta, k, quadratic(k, theta))
