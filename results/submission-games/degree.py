"""Finite checks for DEGREE.md. Run with python -B degree.py. No external dependencies."""
from itertools import permutations, product


def require(condition, message):
    if not condition:
        raise RuntimeError(message)


def mask(values):
    return sum(1 << e for e in values)


def subsets(s):
    a = s
    while True:
        yield a
        if not a:
            break
        a = (a - 1) & s


def graph(sequence, cycle):
    vertices = list(range(len(sequence) + int(not cycle)))
    if cycle:
        vertices.append(0)
    return dict(zip(sequence, zip(vertices, vertices[1:])))


def schedule(g, order, submission):
    """Direct sequential simulation from voter balances, in eighths of time."""
    pending = [e for e in order if submission >> e & 1]
    last = {v: 0 for edge in g.values() for v in edge}
    events = []
    while pending:
        def due(e):
            u, v = g[e]
            return 8 + last[u] + last[v]
        e = min(pending, key=due)
        time, fraction = divmod(due(e), 2)
        require(not fraction and time in (4, 6, 8, 9), 'not fraction and time in (4, 6, 8, 9)')
        require(not events or events[-1][0] <= time, 'not events or events[-1][0] <= time')
        u, v = g[e]
        last[u] = last[v] = time
        pending.remove(e)
        events.append((time, e))
    return events


def check_mes():
    """Test weak elimination using actual payoffs of all remaining bit assignments."""
    cases = 0
    paired = 0
    for n in range(2, 6):
        full = (1 << n) - 1
        for cycle in ([False, True] if n >= 3 else [False]):
            g = graph(range(n), cycle)
            adj = {e: [f for f in g if f != e and set(g[e]) & set(g[f])] for e in g}
            for order in permutations(g):
                if cycle and order[0] != 0:   # rotation
                    continue
                winners = {s: mask(e for t,e in schedule(g, order, s) if t == 4)
                           for s in subsets(full)}
                sources = {e for e in g if all(order.index(e) < order.index(f) for f in adj[e])}
                for red in range(1, full, 2):  # owner symmetry
                    colors = red, full ^ red
                    def payoff(s, owner):
                        return (winners[s] & owner).bit_count()
                    fixed, free = 0, full
                    for e in (*reversed(order), *order):
                        if not (free >> e & 1):
                            continue
                        owner = next(c for c in colors if c >> e & 1)
                        bit = 1 << e
                        diffs = [payoff(fixed | s | bit, owner) - payoff(fixed | s, owner)
                                 for s in subsets(free ^ bit)]
                        if min(diffs) < 0 < max(diffs):
                            require(e in sources, 'e in sources')
                            continue
                        free ^= bit
                        if min(diffs) >= 0:
                            fixed |= bit
                    for c in colors:
                        for a in subsets(free & c):
                            for b in subsets(free & (full ^ c)):
                                require((payoff(fixed | a | b, c) - payoff(fixed | b, c)
                                        == payoff(fixed | a, c) - payoff(fixed, c)), '(payoff(fixed | a | b, c) - payoff(fixed | b, c) == payoff(fixed | a, c) - payoff(fixed, c))')
                    profile = fixed
                    for c in colors:
                        profile |= max(subsets(free & c), key=lambda s: payoff(fixed | s, c))
                    for c in colors:
                        if not profile & c:
                            profile |= c & -c
                    for c in colors:
                        require(payoff(profile, c) == max(
                            payoff((profile & ~c) | s, c) for s in subsets(c) if s), 'payoff(profile, c) == max( payoff((profile & ~c) | s, c) for s in subsets(c) if s)')
                    optimal = []
                    for c in colors:
                        other = full ^ c
                        best = set()
                        for fixed_bits in subsets(other):
                            if not fixed_bits:
                                continue
                            values = {fixed_bits | reply: (payoff(fixed_bits | reply,c),
                                                            payoff(fixed_bits | reply,other))
                                      for reply in subsets(c) if reply}
                            ideal = max(x for x,y in values.values()), min(y for x,y in values.values())
                            simultaneous = {s for s,v in values.items() if v == ideal}
                            require(simultaneous, 'simultaneous')
                            best.update(simultaneous)
                            paired += 1
                        optimal.append(best)
                    if not cycle:
                        require(optimal[0] & optimal[1], 'optimal[0] & optimal[1]')
                    cases += 1
    print("MES elimination and equilibrium checks:", cases)
    print("Fixed submissions with simultaneous response extrema:", paired)


def check_failure():
    g = graph(range(6), True)
    g[6] = (6, 7)
    order = [0, 3, 2, 4, 1, 5, 6]
    d = mask([0,1,2,5])
    a = mask([3,4,6])
    out = {}
    for x in subsets(d):
        for y in subsets(a):
            if x and y:
                w = mask(e for _, e in schedule(g, order, x | y)[:3])
                out[x,y] = (w & d).bit_count(), (w & a).bit_count()
    require(len(out) == 105, 'len(out) == 105')
    for x,y in out:
        require(max(out[z,y][0] for z in subsets(d) if z) >= 2, 'max(out[z,y][0] for z in subsets(d) if z) >= 2')
        require(max(out[x,z][1] for z in subsets(a) if z) >= 2, 'max(out[x,z][1] for z in subsets(a) if z) >= 2')
        require(sum(out[x,y]) <= 3, 'sum(out[x,y]) <= 3')
    print("Seven-project counterexample, no equilibrium among", len(out), "profiles")


def check_mixed():
    count = 0
    for cycle in (False, True):
        g = graph(range(8) if cycle else [6,7,0,1,2,3,4], cycle)
        order = [e for e in [6,2,4,7,3,1,0,5] if e in g]
        d, a = mask([0,3]), mask(g) ^ mask([0,3])
        for s in subsets(mask(g)):
            events = schedule(g, order, s)
            w = mask(e for t,e in events if t == 4 or (t == 6 and e in order[:5]))
            x, y = (w & d).bit_count(), (w & a).bit_count()
            if (s & d) == d:
                require(y <= 4 and (y < 4 or x >= 1), 'y <= 4 and (y < 4 or x >= 1)')
            if (s & a) == mask([2,4,7]):
                require((x,y) == (0,3), '(x,y) == (0,3)')
            if (s & a) == mask([1,4,6,7]):
                require(x <= 1 and y == 4, 'x <= 1 and y == 4')
            count += 1
    print("Mixed cycle and path submissions:", count)


def check_variables():
    count = 0
    for n in (1,2):
        for cycle in (False,True):
            local = range(7) if cycle else [5,6,0,1,2,3,4]
            g = graph([7*i+k for i in range(n) for k in local], cycle)
            order = [7*i+k for k in (0,2,1,6,3,4,5) for i in range(n)]
            patterns = set()
            for first, second in [([0,3],[1,6,4]), ([2,6],[1,3,5])]:
                patterns.add(tuple(mask(7*i+k for i in range(n) for k in which)
                                   for which in [first, second]))
            seen = set()
            for s in subsets(mask(g)):
                events = schedule(g, order, s)
                row = tuple(mask(e for t,e in events if t == r) for r in [4,6])
                f = sum(x.bit_count() for x in row)
                require(f <= 5*n, 'f <= 5*n')
                if f == 5*n:
                    seen.add(row)
                    if cycle:
                        require(row in patterns, 'row in patterns')
                count += 1
            require(patterns <= seen, 'patterns <= seen')
    print("One- and two-block variable submissions:", count)


def check_combined():
    """Two-clause, one-variable elections. Signs indicate positive literals."""
    checked = 0
    formulas = ([True]*3+[False]*3, [True]*3+[False,True,False])
    for signs, regular in product(formulas, [False,True]):
        m, w = len(signs), 2*len(signs)
        k, ell = 5*m+2, 5*w
        g = {}
        next_voter = 0

        def add(n, cycle):
            nonlocal next_voter
            seq = list(range(len(g), len(g)+n))
            for e,(u,v) in graph(seq,cycle).items():
                g[e] = (u+next_voter, v+next_voter)
            next_voter += n + int(not cycle)
            return seq

        var = add(7*m, True)
        blocks = [var[7*i:7*i+7] for i in range(m)]
        mixed = [add(8, True) for _ in range(w)]
        paths = [add(2, False) for _ in range(w)]
        pad = add(2, False)
        require(len(g) == 27*m+2, 'len(g) == 27*m+2')
        extra = [add(2,False) for _ in range(m+1)] if regular else []
        k += len(extra)
        closing = []
        if regular:
            for pair in paths + [pad] + extra:
                closing.append(len(g))
                g[len(g)] = (g[pair[1]][1], g[pair[0]][0])
            require(len(g) == next_voter == 2*(k+ell), 'len(g) == next_voter == 2*(k+ell)')

        def positions(rows, indices):
            return [row[i] for row in rows for i in indices]

        order = positions(blocks,[0,2]) + positions(paths+[pad]+extra,[0])
        order += positions(mixed,[6,2,4,7,3]) + positions(blocks,[1])
        cuts = []
        n_paths = 0
        for j in range(2):
            sub = range(3*j, 3*j+3)
            order += [blocks[i][6 if signs[i] else 3] for i in sub]
            stop = 1+3*j
            order += positions(paths[n_paths:stop],[1])
            n_paths = stop
            cuts.append(len(order))
            order += [blocks[i][3 if signs[i] else 6] for i in sub]
        order += positions(blocks,[4,5]) + positions(paths[n_paths:],[1])
        cuts.append(len(order))
        order += [pad[1]] + positions(mixed,[1,0,5])
        order += positions(extra,[1]) + closing
        require(sorted(order) == list(g), 'sorted(order) == list(g)')
        rank = {e:i for i,e in enumerate(order)}
        owner = mask(var + pad + positions(mixed,[0,3]) + positions(extra,[0,1]) + closing[w:])
        for truth in (True,False):
            row = [0,1,3,4,6] if truth else [1,2,3,5,6]
            d_edges = positions(blocks,row)+pad+positions(mixed,[0,3])+positions(extra,[0,1])
            sats = [sum(sign == truth for sign in signs[i:i+3]) for i in [0,3]]
            for high in range(w+1):
                a_edges = positions(paths,[0,1])+positions(mixed[:high],[1,4,6,7])
                a_edges += positions(mixed[high:],[2,4,7])
                run = schedule(g,order,mask(d_edges+a_edges))
                def counts(winners):
                    x = sum((owner>>e)&1 for t,e in winners)
                    return x, len(winners)-x
                for j,cut in enumerate(cuts):
                    event = [(t,e) for t,e in run if t==4 or t==6 and rank[e]<cut]
                    if j < 2:
                        require(counts(event) == (len(extra)+1+3*m+3*j+sats[j]+high,
                                                 4*w+1+3*j+high), 'counts(event) == (len(extra)+1+3*m+3*j+sats[j]+high, 4*w+1+3*j+high)')
                    else:
                        require(counts(event) == (k-1+high,ell+high), 'counts(event) == (k-1+high,ell+high)')
                x,y = counts(run[:k+ell])
                require(x+y == k+ell, 'x+y == k+ell')
                require((y > ell) == any(high == w-3*j and not sats[j] for j in [0,1]), '(y > ell) == any(high == w-3*j and not sats[j] for j in [0,1])')
                if high == 0:
                    require((x,y) == (k,ell), '(x,y) == (k,ell)')
                checked += 1
    print("Combined two-clause elections, canonical profiles:",checked)


if __name__ == "__main__":
    check_mes()
    check_failure()
    check_mixed()
    check_variables()
    check_combined()
