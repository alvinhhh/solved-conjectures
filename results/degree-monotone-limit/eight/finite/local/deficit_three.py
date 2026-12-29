"""Finite local checks for the two-peak deficit-three argument. No graph saturation search."""
from collections import Counter
from itertools import combinations, product


def require(test, *detail):
    if not test:
        raise ValueError(detail)


def cubic_checks():
    tested = 0
    tight = []
    for m in range(2, 7):
        for a, b in product((0, 1), repeat=2):  # 1 means a low at that end
            # Enter from either end. A prefix can also begin within the path.
            lengths = [max(i+1+a, m-i+b) for i in range(m)]
            if max(lengths) > 6:
                continue
            highs = [2-a] + [1]*(m-2) + [2-b]
            allowance = 2*(m-1) + 3*sum(h-1 for h in highs)
            # A W mark needs five preceding vertices. U cannot see a single high incidence.
            cost = sum(h*(0 if t == 6 else 2 if t == 5 else int(h == 2))
                       for t, h in zip(lengths, highs))
            require(allowance-cost >= max(2, a+b), m, a, b, allowance, cost)
            if any(t == 4 and h == 2 for t, h in zip(lengths, highs)):
                tight.append((m, a, b, allowance, cost))
                require(allowance-cost >= 5, 'U entry', m, a, b)
            tested += 1
    require(tight == [(3, 0, 1, 7, 2), (3, 1, 0, 7, 2), (4, 0, 0, 12, 4)], tight)
    print('feasible oriented nonrow patterns', tested, 'double ends supplying four', tight)


def connected_graphs(m):
    # Above order four the budget excludes cycles. Generate trees by adding leaves,
    # retaining one representative per shape by minimizing rooted encodings.
    if m >= 5:
        seen = set()
        for base in connected_graphs(m-1):
            if sum(map(len, base)) != 2*(m-2):
                continue
            for x in range(m-1):
                adj = [s.copy() for s in base] + [{x}]
                adj[x].add(m-1)
                def rooted(v, parent):
                    return tuple(sorted(rooted(w, v) for w in adj[v] if w != parent))
                key = min(rooted(v, None) for v in range(m))
                if key not in seen:
                    seen.add(key)
                    yield adj
        return
    pairs = list(combinations(range(m), 2))
    for flags in product((0, 1), repeat=len(pairs)):
        adj = [set() for _ in range(m)]
        for (x, y), flag in zip(pairs, flags):
            if flag:
                adj[x].add(y)
                adj[y].add(x)
        seen = {0}
        for _ in range(m-1):
            seen = seen.union(*(adj[x] for x in seen))
        if len(seen) == m:
            yield adj


def paths(adj, path):
    yield path
    for x in adj[path[-1]].difference(path):
        yield from paths(adj, path+(x,))


def classify(adj, seq, one):
    # 'one' applies the sharper high suffix bound when A=1.
    m = len(adj)
    q = list(map(len, adj))
    f = sum(q)//2
    W, U, P = ({i for i, c in enumerate(seq) if c == t} for t in 'WUP')
    if len(P) > 2 or (W | U and len(P) > 1):
        return
    slots = [4-q[i]-int(i not in P) for i in range(m)]
    if min(slots) < 0:
        return
    s = min(len(U), 2)
    C = 4*f - sum(q[i] for i in U) - 2*len(W)
    if s+C > 6:
        return
    # For each required endpoint, track all sets of slots spent on long entries.
    # Even allow a single entry incidence to serve arbitrarily many witnesses.
    used = {frozenset()}
    for v in (W | P if W | U else set()):
        required = adj[v] - (P if v in W else set())
        choices = set()
        for path in paths(adj, (v,)):  # reversed equal segment
            if not required.issubset(path):
                continue
            i = path[-1]
            need = (6 if v in W else 7) - len(path)
            if need > 0 and slots[i] == 0:
                continue
            if need >= 3 and s+C >= 5:
                continue
            if need >= 4 and i in U and adj[i] & W:
                continue
            choices.add(frozenset([i]) if need >= 3 else frozenset())
        used = {a | b for a in used for b in choices}
        if not used:
            return
    weights = []
    for i in range(m):
        longest = 0
        for path in paths(adj, (i,)):
            j = path[-1]
            extra = 0 if j in P else 1 if one or j in W else 7
            # A high path of length five must start with an equal edge.
            longest = max(longest, min(4, 1+extra) if len(path) == 1 else len(path)+extra)
        weights.append(4 if i in W and longest >= 4 else int(longest >= 5))
    G = max(sum((slots[i]-int(i in spent))*weights[i] for i in range(m)) for spent in used)
    D = G-C-4*f
    detail = (adj, seq, one, s, C, G, D)
    require(f == m-1, 'cycle', detail)
    if not W or not U:
        require(D < 0, 'unmixed', detail)
        return 'unmixed'
    key = (m, len(U), len(P), tuple(sorted(q[i] for i in W)), tuple(sorted(q[i] for i in U)))
    cap = {(3,1,0,(1,1),(2,)): ('WUW', 8, -2),
           (4,2,0,(1,1),(2,2)): ('WUUW', 16 if one else 18, 0 if one else 2),
           (4,1,0,(1,1,1),(3,)): ('star', 16, 1)}
    require(key in cap, 'unexpected mixed case', detail)
    name, g, d = cap[key]
    require(G <= g and D <= d, name, detail)
    return name


def components():
    counts = Counter()
    total = 0
    for m, number in zip(range(2, 7), (1, 4, 38, 3, 6)):
        graphs = list(connected_graphs(m))
        require(len(graphs) == number, m, len(graphs))
        for adj in graphs:
            for seq in product('WUP', repeat=m):
                total += 1
                for one in (False, True):
                    counts[one, classify(adj, seq, one)] += 1
    print('component colorings per regime', total)
    for one in (False, True):
        print('A=1' if one else 'general', {str(k): v for (a,k),v in counts.items() if a == one})


if __name__ == '__main__':
    cubic_checks()
    components()
