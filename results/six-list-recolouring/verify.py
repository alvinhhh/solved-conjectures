#!/usr/bin/env python3
"""Checker for "A logarithmic bound for 6-list-recolouring of graphs with maximum average degree
below 15/4", with k(eps) = 4488 (5 + floor_nat(5 log_{3/2}(1/eps))).

Standard library only.  Run both
    python3 -B verify.py          (normal pass)
    python3 -B -O verify.py       (optimised pass)
No check uses `assert`, so both passes test the same things; the script first proves that a
failing check raises in the running interpreter mode.  Optional arguments: SEED RUNS_B RUNS_6.

WHAT IS TESTED (evidence for the write-up, not a proof of it)
 S1  Lemma 4 arithmetic, exact, |H| = 1..2000 and three values of k each.
 S2  Lemma 3: one edge, all 4^7 event patterns on 7 steps; 3000 random forests.
 S3  Lemma 10 weights and Lemma 9 charges, exact, all degree types with d <= 12.
 S4  Lemma 11 with the truncation error G(T+1): every multiset of active entering costs,
     T = 4..30, 45, 60 (floating point, tolerance 1e-12); the polynomial inequality f >= 0
     exactly on a rational grid; the two theta inequalities exactly.
 S5  End of proof, exact rational arithmetic, 2317 values of eps including eps >= 1:
     T = 4 + floor_nat(5 log_{3/2}(1/eps)) gives G(T+1) < eps and k = 4488(T+1) = 1122(4T+4);
     for eps <= 1 the same test fails for T-1, so T is least for this argument.
 S6  Proposition 3 (comparison with 1000*4^ceil(1/eps), and 3 for eps >= 3/4), exactly:
     3005 rational eps including the breakpoints 1/3, 4/9, 1/2, 3/4 and points next to them;
     eps = 1/m for m < 3000; the integer inequalities used in its proof.
 D1  Lemmas 1, 3, 4 and target correction together, with the true constants 66/35/1122:
     random H with |H| <= 7 (trees plus extra edges), k = 1122|H|, random and adversarially
     patterned outside sequences.  Every recolouring is checked for properness and list
     membership; every gap, yield, window hypothesis, the Lemma 1 bound and the final
     bound k-30 are checked.  Vertices of H choose, among the colours the proof allows, the
     one that the outside sequence attacks soonest (a greedy adversary, not a worst case).
 D2  Lemma 7 (weak pair and star) with p = 6, 40 <= k <= 400, final bound k.
NOT TESTED: the reducibility bookkeeping of Lemmas 5, 6, 8, 10 (graph-theoretic, read the
proof); outside vertices adjacent to one another; |H| > 7; all sequences (D1/D2 sample).
"""
import sys, random, itertools
from fractions import Fraction as Fr


class CheckFailed(Exception):
    pass


def need(cond, msg="check failed"):
    if not cond:
        raise CheckFailed(msg)


# ----------------------------------------------------------------- static checks
def s1_arith():
    for h in range(1, 2001):
        P = 66 * (h - 1)
        for k in (1122 * h, 1122 * h + 1, 5000 * h + 17):
            need(k >= 17 * P + 8 and P + 5 <= k - 30 and Fr(2 * k, 3) + 1 + P + 3 <= k - 30)
            need(h == 1 or k - 66 >= 200)
    for h in range(2, 41):                       # the floor inequality itself
        k = 1122 * h
        for Pv in range(35, 66 * (h - 1) + 1):
            need((k - Pv) // 8 >= 2 * Pv + 1)
            Yv = Pv - 35                         # busy / idle tight 4-vertex
            need((k - Pv) + 1 + Yv + 4 == k - 30 and (k - Pv - 1) + Yv + 4 == k - 32)
        need(Fr(2 * k - 66, 2) + 1 + 2 == k - 30 and (k - 66) + 2 == k - 64)
    return "S1 Lemma 4 arithmetic: ok"


def halve(Ev, Jv, Ew, Jw):
    """One edge of Lemma 3. E = sorted event steps, J = (lo, hi) inclusive; (1, 0) is empty."""
    A = [s for s in Ev if Jv[0] <= s <= Jv[1]]
    B = [s for s in Ew if Jw[0] <= s <= Jw[1]]
    if not A:
        return (1, 0), Jw
    if not B:
        return Jv, (1, 0)
    tv, tw = A[(len(A) + 1) // 2 - 1], B[(len(B) + 1) // 2 - 1]
    if tv <= tw:
        return (Jv[0], tv), ((tw if tv < tw else tw + 1), Jw[1])
    return (tv, Jv[1]), (Jw[0], tw)


def inside(E, J):
    return sum(1 for s in E if J[0] <= s <= J[1])


def disjoint(J1, J2):
    return J1[0] > J1[1] or J2[0] > J2[1] or J1[1] < J2[0] or J2[1] < J1[0]


def s2_windows(rng):
    n = 7
    for pat in itertools.product(range(4), repeat=n):
        Ev = [t for t in range(n) if pat[t] & 1]
        Ew = [t for t in range(n) if pat[t] & 2]
        Jv, Jw = halve(Ev, (0, n - 1), Ew, (0, n - 1))
        need(disjoint(Jv, Jw) and inside(Ev, Jv) >= len(Ev) // 2 and inside(Ew, Jw) >= len(Ew) // 2)
    for _ in range(3000):
        m, n = rng.randint(2, 7), rng.randint(1, 60)
        par = [-1] + [rng.randrange(v) if rng.random() < 0.8 else -1 for v in range(1, m)]
        E = [sorted(rng.sample(range(n), rng.randint(0, n))) for _ in range(m)]
        J, deg = [(0, n - 1)] * m, [0] * m
        edges = [(v, par[v]) for v in range(1, m) if par[v] >= 0]
        rng.shuffle(edges)
        for v, w in edges:
            J[v], J[w] = halve(E[v], J[v], E[w], J[w])
            deg[v] += 1
            deg[w] += 1
        for v, w in edges:
            need(disjoint(J[v], J[w]))
        for v in range(m):
            need(inside(E[v], J[v]) >= len(E[v]) // 2 ** deg[v])
    return "S2 Lemma 3: ok (16384 patterns, 3000 forests)"


def s3_types():
    types = [(dr, q) for dr in range(1, 5) for q in range(0, dr + 1) if dr + q - 5 >= 0]
    need(sorted(types) == [(3, 2), (3, 3), (4, 1), (4, 2), (4, 3), (4, 4)])
    for T in range(4, 400):
        for dr, q in types:
            need(1 + dr - q + (dr + q - 4) * T <= 4 * T + 4)
    for dr, q in types:
        if dr + q - 5 <= 1:
            need(1 + dr - q <= 4)
    for d in range(4, 13):                      # Lemma 9
        for vw in range(d + 1):                 # very weak neighbours
            for wk in range(d + 1 - vw):        # weak 3-neighbours
                for nw in range(d + 1 - vw - wk):   # non-weak 3-neighbours
                    q = d - vw - wk - nw
                    dr = q + nw
                    ch = 4 * d - 15 - 2 * vw - Fr(3, 2) * wk - nw
                    if dr <= 4:
                        need(ch >= (dr + q - 5) - 2 + 2 * (d - 4))
                    else:
                        need(ch >= q)
    return "S3 types, weights, charges: ok"


LAM = 2.0 / 3.0
INF = 10 ** 9


def G(c):
    return LAM ** (max(c - 4, 0) / 5.0)


def s4_discharge():
    worst = 0.0
    for T in list(range(4, 31)) + [45, 60]:
        GT = G(T + 1)                            # truncation error of Lemma 11
        g = lambda c: G(c) if c <= T else 0.0
        vals = list(range(1, T + 1)) + [INF]
        for e in itertools.product(vals, repeat=3):              # type (4,3): ch* >= 0
            if sum(1 for x in e if x <= T) > 2:
                continue
            out = [2 + min(e[j] for j in range(3) if j != w) for w in range(3)]
            sur = sum(g(c) for c in out) - sum(g(c) for c in e)
            need(sur >= -4 * GT - 1e-12, "type 3")
            worst = min(worst, sur / GT)
        for e in itertools.combinations_with_replacement(vals, 4):   # type (4,4): ch* >= 1
            if e[3] <= T:
                continue                                         # at most 3 active
            out = [1 + sum(sorted(e[j] for j in range(4) if j != w)[:2]) for w in range(4)]
            sur = 1 + sum(g(c) for c in out) - sum(g(c) for c in e)
            need(sur >= -4 * GT - 1e-12, "type 4")
            worst = min(worst, sur / GT)
        for c1 in range(1, T + 3):
            need(G(c1 + 2) >= LAM ** 0.4 * G(c1) - 1e-15)
            for c2 in range(1, T + 3):
                need(G(1 + c1 + c2) >= LAM * G(c1) * G(c2) - 1e-15)
    need(Fr(4, 9) >= Fr(1, 32) and Fr(4, 9) >= Fr(32, 243))      # 2 theta >= 1, 3 theta >= 2
    N, lam = 48, Fr(2, 3)
    for i in range(N + 1):
        for j in range(i + 1):
            for l in range(j + 1):
                u1, u2, u3 = Fr(i, N), Fr(j, N), Fr(l, N)
                need(1 - u1 - u2 - u3 + lam * (2 * u1 * u2 + u1 * u3 + u2 * u3) >= 0)
    return "S4 Lemma 11: ok (worst Sur/G(T+1) = %.3f, allowed -4)" % worst


def nat_floor_5log(x):
    """floor_nat(5 log_{3/2} x) for rational x > 0, exactly: the largest m >= 0 with (3/2)^m <= max(1,x)^5."""
    m = 0
    while Fr(3, 2) ** (m + 1) <= x ** 5:
        m += 1
    return m


def s5_end():
    eps_list = ([Fr(j, 400) for j in range(1, 300)] + [Fr(1, m) for m in range(2, 2001)]
                + [Fr(j, 4) for j in range(3, 16)] + [Fr(1, 4 * n) for n in (1, 2, 3, 10, 10 ** 3, 10 ** 6)])
    for eps in eps_list:
        m = nat_floor_5log(1 / eps)
        T = 4 + m
        need(Fr(2, 3) ** (T - 3) < eps ** 5, "G(T+1) < eps")
        need(4488 * (5 + m) == 4488 * (T + 1) == 1122 * (4 * T + 4) and 4 * T + 4 >= 20)
        need(eps > 1 or Fr(2, 3) ** (T - 4) >= eps ** 5, "T-1 would also work")
    return "S5 choice of T: ok (%d values of eps)" % len(eps_list)


def s6_compare():
    def new(eps):
        return 4488 * (5 + nat_floor_5log(1 / eps))

    def old(eps):                                # the published constants
        if eps >= Fr(3, 4):
            return 3
        x = 1 / eps
        return 1000 * 4 ** (-(-x.numerator // x.denominator))

    d = Fr(1, 10 ** 6)
    pts = [Fr(j, 1800) for j in range(1, 3000)] + [b + s * d for b in (Fr(1, 3), Fr(4, 9), Fr(1, 2)) for s in (-1, 1)]
    for eps in pts:
        a, b = new(eps), old(eps)
        if eps >= Fr(1, 2):
            need(b < a and a >= 22440 and b <= 16000, "range eps >= 1/2")
        elif eps > Fr(4, 9):
            need(a < b and a <= 62832 and b == 64000, "range (4/9, 1/2)")
        elif eps >= Fr(1, 3):
            need(b < a and b == 64000 and 67320 <= a <= 80784, "range [1/3, 4/9]")
        else:
            need(a < b, "range eps < 1/3")
    for m in range(4, 3000):
        need(new(Fr(1, m)) < old(Fr(1, m)))
    need(Fr(9, 4) ** 5 == Fr(3, 2) ** 10 and 3 ** 5 * 2 ** 14 < 3 ** 14 and 2 ** 5 * 2 ** 8 >= 3 ** 8)
    need(4488 * 5 == 22440 and 4488 * 14 == 62832 and 4488 * 15 == 67320 and 4488 * 18 == 80784)
    for m in range(4, 600):                      # m < (3/2)^m and 4488(5m+4) < 1000*4^m
        need(m * 2 ** m < 3 ** m and 4488 * (5 * m + 4) < 1000 * 4 ** m)
    return "S6 comparison with the published constants: ok (%d + 2996 values of eps)" % len(pts)


# ----------------------------------------------------------------- dynamic checks
def run_extension(rng, h, adj, par, L, col, steps, beta, k, rule, limit):
    """Extend the outside sequence `steps` over H = {0..h-1}; verify everything; return stats."""
    ev = [[] for _ in range(h)]
    for t, (x, b) in enumerate(steps):
        for v in adj[x]:
            ev[v].append((t, b))
    M = [len(e) for e in ev]
    c = [5 - len(adj[v]) for v in range(h)]
    need(all(cv >= 1 for cv in c))
    p, J = rule(h, adj, par, c, M, ev, k, len(steps))
    need(p[0] == 0)
    y = [sum(p[u] for u in range(1, h) if par[u] == v) for v in range(h)]
    for v in range(1, h):                        # hypotheses of Lemma 1
        if p[v] > 0:
            need(inside([s for s, _ in ev[v]], J[v]) >= (c[v] + 1) * p[v] + c[v], "window too small")
            need(p[par[v]] == 0 or disjoint(J[v], J[par[v]]), "windows meet")
    ptr, nass, clock = [0] * h, [0] * h, 0
    reg, yl = [[] for _ in range(h)], [[] for _ in range(h)]

    def free(v, skip=-1):
        used = {col[u] for u in adj[v] if u != skip}
        used.add(col[v])
        return [a for a in L[v] if a not in used]

    def coming(v, start, cnt):
        return {b for _, b in ev[v][start:start + cnt]}

    def pick(v, cand, start):
        """Movers may take any allowed colour: usually take the one hit soonest by a later event."""
        if rng.random() < 0.1:
            return rng.choice(cand)
        first = {}
        for j in range(start, min(start + 40, len(ev[v]))):
            first.setdefault(ev[v][j][1], j)
        return min(cand, key=lambda a: (first.get(a, 10 ** 9), a))

    def recolour(v, a):
        need(a in L[v] and a != col[v] and all(col[u] != a for u in adj[v]), "improper move")
        col[v] = a

    for t, (x, b) in enumerate(steps):
        for v in sorted(adj[x]):
            if col[v] != b:
                continue
            i = ptr[v]                           # the pending step is event i+1 of v
            need(ev[v][i][0] == t)
            if p[v] > 0 and J[v][0] <= t <= J[v][1] and nass[v] < p[v]:      # assisted
                w = par[v]
                cand = [a for a in free(v, w) if a not in coming(v, i + 1, c[v])]
                need(cand, "no colour for an assisted move")
                a = col[w] if (col[w] in cand and rng.random() < 0.8) else pick(v, cand, i + 1)
                if col[w] == a:                  # the parent yields
                    hh = ptr[w] + (1 if x in adj[w] else 0)
                    cw = [z for z in free(w) if z not in coming(w, hh, c[w] - 1)]
                    need(cw, "no colour for a yield")
                    recolour(w, pick(w, cw, hh))
                    clock += 1
                    yl[w].append((clock, t))
                nass[v] += 1
                recolour(v, a)
                clock += 1
                reg[v].append((i + 1, True, clock, t))
            else:                                # ordinary
                cand = [a for a in free(v) if a not in coming(v, i + 1, c[v] - 1)]
                need(cand, "no colour for an ordinary move")
                recolour(v, pick(v, cand, i + 1))
                clock += 1
                reg[v].append((i + 1, False, clock, t))
        need(b in L[x] and b != col[x] and all(col[u] != b for u in adj[x]), "outside step blocked")
        col[x] = b
        for v in adj[x]:
            ptr[v] += 1
    stats = {"yields": 0, "tightA": 0, "adjwin": 0, "assisted": sum(nass)}
    for v in range(h):
        bad = 0
        for a, b2 in zip(reg[v], reg[v][1:] + [None]):
            if b2 is None:
                bad += a[1]
                continue
            gap = b2[0] - a[0]
            need(gap >= c[v], "gap below c")
            yielded = any(a[2] < yc < b2[2] for yc, _ in yl[v])
            need(not (a[1] and not yielded) or gap >= c[v] + 1, "assisted gap below c+1")
            bad += (a[1] and gap < c[v] + 1)
        need(bad <= 1, "two assisted moves lost their gap")
        need(len(yl[v]) <= y[v], "too many yields")
        need(not ({t for _, t in yl[v]} & {r[3] for r in reg[v]}), "regular move and yield in one step")
        need(all(not (J[v][0] <= t <= J[v][1]) for _, t in yl[v]) or p[v] == 0, "yield inside own window")
        cnt = len(reg[v]) + len(yl[v])
        boundA = Fr(M[v] - p[v], c[v]) + 1 + y[v] if p[v] > 0 else -(-M[v] // c[v]) + y[v]
        need(cnt <= boundA, "Lemma 1 bound")
        stats["tightA"] += (cnt + 1 > boundA and M[v] > 0)
        stats["yields"] += len(yl[v])
        stats["adjwin"] += (v > 0 and p[v] > 0 and p[par[v]] > 0)
    corr = [0] * h                               # target correction (Lemma 2)
    order = list(range(h))
    rng.shuffle(order)
    for v in order:
        if col[v] != beta[v]:
            for w in sorted(adj[v]):
                if col[w] == beta[v]:
                    need(w < h, "outside vertex blocks the target")
                    f = free(w)
                    need(f, "no colour in the correction")
                    recolour(w, rng.choice(f))
                    corr[w] += 1
            recolour(v, beta[v])
            corr[v] += 1
    for v in range(h):
        need(col[v] == beta[v] and corr[v] <= sum(1 for u in adj[v] if u < h) + 1)
        total = len(reg[v]) + len(yl[v]) + corr[v]
        need(total <= limit, "final bound: %d > %d" % (total, limit))
        stats["slack"] = min(stats.get("slack", 10 ** 9), limit - total)
    return stats


def rule_margin(h, adj, par, c, M, ev, k, nsteps):
    """The choice of p_v and of the windows in Lemma 4."""
    e = [sum(1 for u in adj[v] if u >= h) for v in range(h)]
    need(e[0] < c[0] and all(e[v] <= c[v] and len(adj[v]) <= 4 for v in range(h)))
    need(k >= 1122 * h)
    P, Y = [0] * h, [0] * h
    for v in range(h - 1, -1, -1):               # parents have smaller labels
        if v > 0 and e[v] == c[v]:
            P[v] = 66 if len(adj[v]) == 3 else Y[v] + 35
        if v > 0:
            Y[par[v]] += P[v]
    busy = [P[v] > 0 and M[v] >= c[v] * (k - P[v]) for v in range(h)]
    p = [P[v] if busy[v] else 0 for v in range(h)]
    J = [(0, nsteps - 1)] * h
    for v in range(1, h):
        w = par[v]
        if busy[v] and busy[w]:
            J[v], J[w] = halve([s for s, _ in ev[v]], J[v], [s for s, _ in ev[w]], J[w])
    return p, J


def rule_attachment(h, adj, par, c, M, ev, k, nsteps):
    """Lemma 7: leaves of the attachment get p = 6 when they have at least 20 events."""
    return [0] + [6 if M[v] >= 20 else 0 for v in range(1, h)], [(0, nsteps - 1)] * h


def make_instance(rng, h, adjH, par, emax, counts_for, pal):
    """Attach outside vertices, lists, colourings and an outside sequence."""
    adj = [set(s) for s in adjH]
    for v in range(h):
        for _ in range(emax[v]):
            old = [x for x in range(h, len(adj)) if v not in adj[x]]
            if old and rng.random() < 0.2:
                x = rng.choice(old)
            else:
                x = len(adj)
                adj.append(set())
            adj[x].add(v)
            adj[v].add(x)
    n = len(adj)
    L = [tuple(sorted(rng.sample(range(pal), 6))) for _ in range(n)]
    col = [None] * n
    for x in range(h, n):
        col[x] = rng.choice(L[x])

    def greedy(fixed):
        out = list(fixed)
        for v in range(h):
            out[v] = None
        for v in range(h):
            out[v] = rng.choice([a for a in L[v] if all(out[u] != a for u in adj[v])])
        return out

    col = greedy(col)
    cnt = counts_for(list(range(h, n)), adj)
    order_mode, colour_mode = rng.choice(["shuffle", "blocks", "chunks"]), rng.choice(["rand", "cyc"])
    seq = []
    if order_mode == "shuffle":
        seq = [x for x in cnt for _ in range(cnt[x])]
        rng.shuffle(seq)
    elif order_mode == "blocks":
        xs = list(cnt)
        rng.shuffle(xs)
        seq = [x for x in xs for _ in range(cnt[x])]
    else:
        left = dict(cnt)
        while any(left.values()):
            x = rng.choice([z for z in left if left[z]])
            m = min(left[x], rng.randint(1, 40))
            seq += [x] * m
            left[x] -= m
    cur = {x: col[x] for x in cnt}
    cyc = {x: rng.sample(L[x], rng.choice([2, 3])) for x in cnt}
    steps = []
    for x in seq:
        pool = cyc[x] if colour_mode == "cyc" else L[x]
        b = rng.choice([a for a in pool if a != cur[x]])
        cur[x] = b
        steps.append((x, b))
    final = list(col)
    for x in cur:
        final[x] = cur[x]
    return adj, L, col, steps, greedy(final)


def d1_margin(rng, runs):
    tot = {"yields": 0, "tightA": 0, "adjwin": 0, "assisted": 0, "cyclic": 0, "slack": 10 ** 9}
    for _ in range(runs):
        h = rng.choice([1, 2, 3, 3, 4, 4, 5, 5, 6, 7])
        k = 1122 * h
        adjH, par = [set() for _ in range(h)], [-1] * h
        for v in range(1, h):
            ok = [z for z in range(v) if len(adjH[z]) < 4]
            mid = [z for z in ok if z > 0 and len(adjH[z]) in (1, 2)]
            u = rng.choice(mid if mid and rng.random() < 0.6 else ok)
            par[v] = u
            adjH[u].add(v)
            adjH[v].add(u)
        cyc = 0
        for _ in range(rng.randint(0, 2)):
            u, v = rng.randrange(h), rng.randrange(h)
            if u != v and v not in adjH[u] and len(adjH[u]) < 4 and len(adjH[v]) < 4:
                adjH[u].add(v)
                adjH[v].add(u)
                cyc = 1
        emax = []
        for v in range(h):
            top = (4 - len(adjH[v])) // 2 if v == 0 else (5 - len(adjH[v])) // 2
            emax.append(top if rng.random() < 0.85 else rng.randint(0, top))

        def counts(xs, adj):
            return {x: (k if rng.random() < 0.9 else rng.randint(0, k)) for x in xs}

        adj, L, col, steps, beta = make_instance(rng, h, adjH, par, emax, counts, rng.choice([6, 6, 7, 8]))
        st = run_extension(rng, h, adj, par, L, col, steps, beta, k, rule_margin, k - 30)
        for key in ("yields", "tightA", "adjwin", "assisted"):
            tot[key] += st[key]
        tot["cyclic"] += cyc
        tot["slack"] = min(tot["slack"], st["slack"])
    return ("D1 Lemma 4, %d runs: ok (%d cyclic H, %d assisted moves, %d yields, %d adjacent window "
            "pairs, %d vertices within 1 of the Lemma 1 bound, least margin below k-30: %d)"
            % (runs, tot["cyclic"], tot["assisted"], tot["yields"], tot["adjwin"], tot["tightA"], tot["slack"]))


def d2_attachments(rng, runs):
    slack, assisted = 10 ** 9, 0
    for i in range(runs):
        k = rng.randint(40, 400)
        if i % 2:                                # weak pair: root v, leaf w
            h, adjH, par, emax = 2, [{1}, {0}], [-1, 0], [2, 2]
        else:                                    # star: centre 0, leaves 1..3
            h, adjH, par, emax = 4, [{1, 2, 3}, {0}, {0}, {0}], [-1, 0, 0, 0], [1, 2, 2, 2]

        def counts(xs, adj):
            out = {x: (k if rng.random() < 0.8 else rng.randint(0, k)) for x in xs}
            good = rng.choice(sorted(x for x in adj[0] if x >= h))   # the neighbour with margin
            out[good] = min(out[good], k - 30)
            return out

        adj, L, col, steps, beta = make_instance(rng, h, adjH, par, emax, counts, rng.choice([6, 6, 7, 8]))
        st = run_extension(rng, h, adj, par, L, col, steps, beta, k, rule_attachment, k)
        slack, assisted = min(slack, st["slack"]), assisted + st["assisted"]
    return "D2 Lemma 7, %d runs: ok (%d assisted moves, least margin below k: %d)" % (runs, assisted, slack)


def main(argv):
    seed = int(argv[1]) if len(argv) > 1 else 20261225
    runs_b = int(argv[2]) if len(argv) > 2 else 160
    runs_6 = int(argv[3]) if len(argv) > 3 else 600
    print("mode: %s (__debug__ = %s), python %s, seed %d"
          % ("normal" if __debug__ else "optimised", __debug__, sys.version.split()[0], seed))
    try:                                         # the checks must be live in this mode
        need(1 + 1 == 3)
    except CheckFailed:
        print("self-test: a false check raises: ok")
    else:
        print("self-test FAILED: checks are inert")
        return 2
    try:                                         # a broken Lemma 3 must be caught
        Jv, Jw = (0, 3), (3, 6)
        need(disjoint(Jv, Jw))
    except CheckFailed:
        print("self-test: overlapping windows are detected: ok")
    else:
        print("self-test FAILED: overlap not detected")
        return 2
    rng = random.Random(seed)
    for job in (s1_arith, lambda: s2_windows(rng), s3_types, s4_discharge, s5_end, s6_compare,
                lambda: d1_margin(rng, runs_b), lambda: d2_attachments(rng, runs_6)):
        print(job())
        sys.stdout.flush()
    print("ALL CHECKS PASSED")
    return 0


if __name__ == "__main__":
    sys.exit(main(sys.argv))
