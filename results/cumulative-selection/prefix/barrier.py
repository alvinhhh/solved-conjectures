"""An integer certificate for a family of deadline and count prefixes."""
from itertools import product
from math import prod

# T represents the multiplier T/B. Entries of the tables represent lower
# bounds in units of 1/B. No floating point or optional assertions are used.
B = 10**12
N, D = 10000, 6001
E = (N-D) * B // N
BASE = ((1, 1), (3, 2), (6, 4), (13, 7), (20, 10), (29, 14), (41, 20),
        (58, 28), (82, 40), (117, 56), (165, 79), (231, 111), (325, 156),
        (455, 219), (638, 309), (896, 435))
REVISED = BASE[:5] + ((30, 15), (44, 21), (62, 30), (88, 42), (123, 59),
                      (172, 82), (239, 114), (331, 157), (455, 219), (638, 309), (896, 434))
EMPTY = (0, 0)
FLAT = (0, 0)  # all earlier J terms vanish


def require(ok, detail):
    if not ok:
        raise ValueError(detail)


def allowed(x, y):
    return x[0] < y[0] and x[1] < y[1]


def H(x):
    return x * (x+1) // 2 if x > 0 else 0


def J(w, r, c):
    return H(w-r) - H(min(c, w)-r)


def arguments(i, groups, past):
    """Only keep future (target, cutoff) queries that can see a past deadline."""
    m = past[i]
    return {FLAT} | {(r, c) for group in groups[i:] for u, r in group
                     for c in range(r-1, min(m, u))}


def table_value(table, i, r, c, past):
    if (r, c) in table:
        return table[r, c]
    # It is safe to forget this query only if every earlier J is zero.
    require(J(past[i], r, c) == 0,
            ('missing value', i+1, r, c))
    return table[FLAT]


def multiplier(i, pair, prior, table, last_min, past):
    """Select a multiplier and verify every required strict inequality."""
    w, q = pair
    t = (64 if i < 4 else 4)*B
    constraints = []
    for c in range(q-1, w):
        v = table_value(table, i, q, c, past)
        own = H(w-q+1) - H(c-q+1)
        a = v - E * (H(w)-H(c)) + B*q*(w-c)
        d = B*own - v
        require(a > 0, ('intercept', i+1, pair, c))
        if d > 0:
            t = min(t, (a*B - 1)//d)
        constraints.append((c, v, own))
    # Cap the following weight to make the partial-column inequality hold.
    if i and q <= prior[0]:
        m, p = prior
        z = last_min[prior]
        limit = N*((q-p)*(B+z)+z)
        if limit < (D*m+N)*B:
            t = min(t, B*limit//((D*m+N)*B-limit))
    require(t > 0, ('multiplier', i+1, pair, prior))
    for c, v, own in constraints:
        require((B+t)*v > B*t*own + B*B*J(w, q, c) - B*(B-E)*(H(w)-H(c)),
                ('canonical layer', i+1, pair, prior, c))
    return t


def check_columns(policy, groups):
    """Check the two local conditions for every possible neighboring state."""
    tested = 0
    for i, stage in enumerate(policy[:-1]):
        for (prior, pair), t in stage.items():
            w, q = pair
            for successor in groups[i+1]:
                r = successor[1]
                if r > w or not allowed(pair, successor):
                    continue
                u = policy[i+1][pair, successor]
                num, den = (1, 1) if u is None else (u, B+u)
                rhs = N*((r-q)*(B+t)+t)
                require((D*w+N)*num*B <= rhs*den, ('one partial row', i+1, pair, successor))
                tested += 1
            if i+2 < len(policy):
                r = min(z for x, z in groups[i+2])
                if r <= w:
                    require(D*w*B <= N*((r-q)*(B+t)+t-B), ('several partial rows', i+1, pair))
                    tested += 1
    return tested


def certify(center):
    groups = [tuple((u, p) for u in range(w-1, w+2) for p in range(q-1, q+2)
                    if i <= p <= u) for i, (w, q) in enumerate(center, 1)]
    # (2, 2) is excluded immediately by the first comparison.
    require(groups[0] == ((1, 1), (2, 1), (2, 2)), 'first group')
    groups[0] = ((1, 1), (2, 1))
    past = [max((w for group in groups[:i] for w, _ in group), default=0)
            for i in range(len(groups))]
    for i, group in enumerate(groups):
        require(all(1 <= q <= w for w, q in group), ('targets', i+1))
    require(N*E == (N-D)*B and 3*D < 2*N, 'constants')
    tables = {(EMPTY, p): {FLAT: E*H(p[0])} for p in groups[0]}
    policy = []
    last_min = {}
    terminal = []
    for i, group in enumerate(groups):
        prev = groups[i-1] if i else (EMPTY,)
        require(set(tables) == {(x, y) for x in prev for y in group if allowed(x, y)}, ('state coverage', i+1))
        if i+1 == len(groups):
            for (prior, (w, q)), table in tables.items():
                slack = table_value(table, i, q, q-1, past) - B*H(w-q+1)
                require(slack > 0, ('last layer', prior, w, q))
                terminal.append(slack)
            policy.append({key: None for key in tables})
            break
        stage = {(prior, pair): multiplier(i, pair, prior, table, last_min, past)
                 for (prior, pair), table in tables.items()}
        policy.append(stage)
        last_min = {pair: min(stage[z, pair] for z in prev if allowed(z, pair)) for pair in group}
        # Before the next deadline, take the minimum over the forgotten pair
        # separately for every argument. This keeps a lower bound on each path.
        keys = arguments(i+1, groups, past)
        nxt = {}
        for pair in group:
            w, q = pair
            low = {}
            for prior in prev:
                if not allowed(prior, pair):
                    continue
                table = tables[prior, pair]
                t = stage[prior, pair]
                for key in keys:
                    if key == FLAT:
                        value, penalty = table[FLAT], 0
                    else:
                        r, c = key
                        value, penalty = table_value(table, i, r, c, past), J(w, r, c)
                    bound = (B+t)*value//B - t*penalty
                    if key not in low or bound < low[key]:
                        low[key] = bound
            # Choices with the same next deadline can share an immutable table.
            by_deadline = {}
            for after in groups[i+1]:
                if not allowed(pair, after):
                    continue
                u = after[0]
                if u not in by_deadline:
                    change = E*(H(u)-H(w)) - B*q*(u-w)
                    by_deadline[u] = {key: val+change for key, val in low.items()}
                nxt[pair, after] = by_deadline[u]
        tables = nxt
    columns = check_columns(policy, groups)
    # A partial next row reaching the preceding deadline can be filled.
    extensions = 0
    for stage in policy[1:]:
        for ((w, q), (u, r)), t in stage.items():
            num, den = (1, 1) if t is None else (t, B+t)
            gain = 0
            for s in range(u, w, -1):
                gain += (D*s + N*(s >= r))*num - N*den*(min(s, r)-q)
                require(gain >= 0, ('row extension', w, q, u, r, s-1))
                extensions += 1
    require(extensions == 72218, extensions)
    print('Whole-row extension inequalities:', extensions)
    require(D*policy[0][EMPTY, (2, 1)] < N*B, 'partial first row')
    triples = [z for z in product(groups[0]+((2, 2),), *groups[1:3])
               if allowed(z[0], z[1]) and allowed(z[1], z[2])]
    count = len(triples) * prod(map(len, groups[3:]))
    require(all(allowed(x, y) for i in range(3, len(groups)) for x in groups[i-1]
                for y in groups[i]), 'independent later pairs')
    require(len(triples) == 81 and count == 9**15, 'count')
    print('Prefixes:', count, 'states:', sum(map(len, policy)))
    print('Partial-column tests:', columns, 'minimum certified lower bound on terminal slack times B:', min(terminal))
    return groups, policy


def direct(path, policy):
    """Independently maximize over all superlevel sets for one fixed path."""
    b = len(path)
    weights = [B**(b-1)]
    total = weights[0]
    for i in reversed(range(b-1)):
        t = policy[i][path[i-1] if i else EMPTY, path[i]]
        value, rem = divmod(t*total, B)
        require(rem == 0, 'weight scaling')
        total += value
        weights.insert(0, value)
    # Maximize from the last row back to the first by counting occupied slots.
    suffix = None
    for i in reversed(range(b)):
        scores = [0]
        for col in range(1, path[i][0]+1):
            gain = D*col*weights[i]
            for j, (w, q) in enumerate(path):
                if w < col:
                    continue
                left = path[i-1][1] - (j == i-1) if i else 0
                right = path[i][1] - (j == i)
                gain -= N*weights[j]*max(0, min(col, right)-left)
            scores.append(scores[-1]+gain)
        if suffix is not None:
            best = suffix[0]
            for h in range(path[i][0]):
                best = max(best, suffix[h])
                scores[h] += best
            scores[-1] += max(suffix)
        suffix = scores
    require(max(suffix[1:]) < 0, ('full shape test', path))


if __name__ == '__main__':
    from pathlib import Path
    lines = Path(__file__).with_name('instance.tsv').read_text().splitlines()
    changed = tuple(tuple(map(int, line.split()[:2])) for line in lines[1:17])
    require(changed == REVISED, 'revised center')
    require(abs(BASE[6][0] - REVISED[6][0]) > 2, 'disjoint families')
    for center in (BASE, REVISED):
        groups, policy = certify(center)
        for path in (center, tuple(min(z) for z in groups), tuple(max(z) for z in groups)):
            direct(path, policy)
    print('Total prefixes:', 2*9**15)
    print('All six direct unrestricted layer maxima are strictly negative.')
