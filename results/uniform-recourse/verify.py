"""Finite checks for the uniform batch recourse theorem (AFTD OP-4472).

Standard library only and deterministic. Run either of
    python3 -I verify.py
    python3 -I -O verify.py
Every test goes through require(), so -O disables nothing. The checks exercise
the individual steps of the written proof on finite cases. They do not replace it.
"""
import itertools
import math
import random
from fractions import Fraction as Q


def require(condition, message):
    if not condition:
        raise RuntimeError("check failed: " + message)


# ---------------------------------------------------------------- constants

def least(predicate):
    """Least positive integer satisfying a monotone predicate."""
    hi = 1
    while not predicate(hi):
        hi *= 2
    lo = hi // 2
    while hi - lo > 1:
        mid = (lo + hi) // 2
        if predicate(mid):
            hi = mid
        else:
            lo = mid
    return hi


def finite_upper(m, h, w, delta, eps):
    """Right side of the finite upper bound (Proposition 2.1)."""
    L = w * delta
    return (m / Q(2 * L) + (h - Q(1, 2)) * L / 2 + Q(delta, 4)
            + eps * m / 2 + (2 * w + 1) * h / (2 * eps * delta) + 5 * w * h)


def check_constants():
    e = Q(1, 2)                                   # worst eta in the sparse range
    require(46 ** 8 == 20047612231936, "46^8")
    require(2 * 2 ** 8 < 23 ** 2, "dense range ratio below 23")
    require(7 + 10 * e ** 2 + Q(36, 100) == Q(986, 100), "9.86")
    require(2 * Q(986, 100) ** 2 < 14 ** 2, "9.86 sqrt 2 below 14")
    require(2 * Q(99, 10) ** 2 > 14 ** 2, "9.9 sqrt 2 would exceed 14")
    require(2 < (4 * Q(36, 100)) ** 2, "sqrt(2)/4 below 0.36")
    require(2 * Q(9, 2) ** 2 < Q(64, 10) ** 2, "4.5 sqrt 2 below 6.4")
    require(e + 8 * e ** 5 + e ** 7 <= 1, "bin loss")
    up = lo = 0.0
    points = 0
    for h in (1, 2, 3, 5, 10, 100, 10 ** 4, 10 ** 8):
        for step in range(0, 260, 3):
            m = math.ceil(h * 2.0 ** (8 + step / 4)) + step % 2
            require(m >= 256 * h, "sparse range")
            eta = (h / m) ** 0.125
            S = math.sqrt((h - 0.5) * m)
            w = least(lambda v: v ** 8 * h >= m)
            delta = 2 * math.isqrt(m // (2 * w * w * (2 * h - 1)))
            require(w >= 2 and delta >= 4, "w and Delta")
            require(w * (w - 1) * delta ** 2 // 2 <= m - 1, "zone capacity")
            eps = Q(w * (h / m) ** 0.75)
            require(0 < eps <= 1, "epsilon")
            upper = float(finite_upper(m, h, w, delta, eps))
            require(upper <= (1 + 15 * eta) * S, "upper coefficient 15")
            up = max(up, (upper / S - 1) / eta)
            # K = 1/eta, J = ceil(h K^2), and J^4 >= h^3 m expresses J >= h K^2
            K = 1 / eta
            J = least(lambda v: v ** 4 >= h ** 3 * m)
            N = 2 * J
            W = (m // 2) // N
            require(W >= 1 and N >= 2 * h, "bins")
            size = J - (h - 1) - J * eta
            require(size > 0, "dominoes remain")
            V = math.sqrt((2 * h - 1) * 2 * W * size)
            # smallest r with (r+4h+NK)/(1-eta) + 2K(r+NK)/J >= V
            r = ((V - (4 * h + N * K) / (1 - eta) - 2 * K * N * K / J)
                 / (1 / (1 - eta) + 2 * K / J))
            require(r >= (1 - 13 * eta) * S, "lower coefficient 13")
            lo = max(lo, (1 - r / S) / eta)
            points += 1
    print("constants: %d parameter points, coefficients %.2f <= 15 and %.2f <= 13"
          % (points, up, lo))


# -------------------------------------------------------------- upper bound

def make_zones(m, w, delta):
    """List of (first rank, end rank, block length)."""
    odd = m % 2
    sizes = [(i * delta * delta // 2, i * delta) for i in range(1, w)]
    middle = m - odd - w * (w - 1) * delta * delta // 2
    require(w >= 2 and middle >= 0 and middle % 2 == 0, "middle zone")
    plan = sizes + [(middle, w * delta)] + sizes[::-1]
    plan[-1] = (plan[-1][0] + odd, plan[-1][1])
    zones = []
    start = 0
    for size, length in plan:
        require(start % 2 == 0, "zones start at even ranks")
        zones.append((start, start + size, length))
        start += size
    require(start == m, "zones cover all ranks")
    return zones


def references(order, zones, marked):
    """(zone, reference, rank of reference) at every rank."""
    out = []
    for t, (a, b, _) in enumerate(zones):
        for x in range(a, b):
            ref, place = ("star", t), a
            for y in range(2 * (x // 2), a - 1, -1):
                if order[y] in marked:
                    ref, place = order[y], y
                    break
            out.append((t, ref, place))
    return out


def edited_before(order, D):
    count = 0
    out = {}
    for g in order:
        out[g] = count
        count += g in D
    return out


def insertions(m, D, places):
    """Reinsert the goods of D into the identity order."""
    sigma = [g for g in range(m) if g not in D]
    for g, p in zip(D, places):
        sigma.insert(min(p, len(sigma)), g)
    return sigma


def exact_case(m, h, w, delta, D, sigma, epsilons):
    """Expected cost of the coupling, exact in marks and shifts, term by term."""
    zones = make_zones(m, w, delta)
    n = 2 * w - 1
    D = set(D)
    orders = (list(range(m)), sigma)
    rank = [{g: x for x, g in enumerate(o)} for o in orders]
    before = [edited_before(o, D) for o in orders]
    zone_at = [t for t, (a, b, _) in enumerate(zones) for _ in range(a, b)]
    outside = [g for g in range(m) if g not in D]
    moved = {g for g in outside if zone_at[rank[0][g]] != zone_at[rank[1][g]]}
    require(len(moved) <= (n - 1) * h, "zone changes")
    Y = D | moved
    edited = sorted(rank[j][g] for j in (0, 1) for g in D)
    span = sum(Q(1, zones[zone_at[x]][2]) for x in range(edited[0], edited[-1] + 1))
    L = w * delta
    main = sum(Q(zones[zone_at[x]][2], 4) for x in edited) + span / 2
    require(main <= Q(m, 2 * L) + (h - Q(1, 2)) * L / 2 + Q(delta, 4)
            + Q(m % 2, 2 * delta), "main terms")
    # per number of marks: exceptional goods, index changes, end costs
    totals = [[Q(0), Q(0), Q(0)] for _ in range(m + 1)]
    edited_reference_seen = 0
    for bits in range(1 << m):
        marked = {g for g in range(m) if bits >> g & 1}
        info = [references(o, zones, marked) for o in orders]
        exceptional = index_changes = end_cost = Q(0)
        for g in outside:
            if g in moved:
                continue
            x = [rank[j][g] for j in (0, 1)]
            (t, ref, p0), (t1, ref1, p1) = info[0][x[0]], info[1][x[1]]
            require(t == t1, "same zone")
            z = [v - v % 2 for v in x]
            shift = (z[0] - p0) - (z[1] - p1)
            if g in marked or ref in Y or ref1 in Y:
                exceptional += 1
                if ref == ref1 and ref in D:
                    # the displacement formula may fail here, so these goods
                    # have to be charged as exceptional
                    between = [before[j][g] - before[j][ref] - 1 for j in (0, 1)]
                    if shift != between[0] - between[1] - (x[0] % 2 - x[1] % 2):
                        edited_reference_seen += 1
                continue
            require(ref == ref1, "references agree")
            parity = x[0] % 2 - x[1] % 2
            require(parity == 0 or edited[0] <= x[0] <= edited[-1], "parity range")
            base = [0, 0] if ref == ("star", t) else [before[j][ref] for j in (0, 1)]
            between = [before[j][g] - base[j] for j in (0, 1)]
            require(shift == between[0] - between[1] - parity, "displacement")
            B = zones[t][2]
            bad = sum((z[0] - p0 + v) // B != (z[1] - p1 + v) // B for v in range(B))
            require(bad <= abs(shift), "shared shift")
            index_changes += Q(bad, B)
        for j in (0, 1):
            for e in D:
                x = rank[j][e]
                t, ref, p = info[j][x]
                B = zones[t][2]
                run = [y for y in range(m) if info[j][y][:2] == (t, ref)]
                total = 0
                for v in range(B):
                    key = (2 * (x // 2) - p + v) // B
                    block = [y for y in run if (2 * (y // 2) - p + v) // B == key]
                    require(block[-1] - block[0] == len(block) - 1, "block interval")
                    total += min(x - block[0], block[-1] - x)
                require(Q(total, B) <= Q(B, 4) + Q(1, 2), "mean end cost")
                end_cost += Q(total, B)
        row = totals[len(marked)]
        row[0] += exceptional
        row[1] += index_changes
        row[2] += end_cost
    for eps in epsilons:
        mean = [sum(eps ** k * (1 - eps) ** (m - k) * totals[k][i]
                    for k in range(m + 1)) for i in range(3)]
        require(mean[0] <= eps * m + 4 * n * h, "exceptional goods")
        require(mean[1] <= (n + 2) * h / (eps * delta) + span, "index changes")
        cost = len(D) + (len(moved) + mean[0] + mean[1]) / 2 + mean[2]
        require(cost <= finite_upper(m, h, w, delta, eps), "finite upper bound")
    return edited_reference_seen


def check_exact_upper():
    rng = random.Random(4472)
    epsilons = (Q(1, 20), Q(1, 4), Q(2, 3), Q(1))
    cases = seen = 0
    for m in (8, 9):
        for a, b in ((0, m - 1), (m - 1, 0), (1, 4), (6, 2), (3, 4)):
            seen += exact_case(m, 1, 2, 2, (a,), insertions(m, (a,), (b,)), epsilons)
            cases += 1
        for h in (2, 3):
            for _ in range(3):
                D = rng.sample(range(m), h)
                sigma = insertions(m, D, [rng.randrange(m) for _ in D])
                seen += exact_case(m, h, 2, 2, D, sigma, epsilons)
                cases += 1
    require(seen > 0, "an edited common reference with unequal displacement occurs")
    print("upper, exact: %d edit pairs over all mark sets" % cases)


def block_flips(order, keys, D):
    """Coin corrections of every block and the end cost of every edited good."""
    first, last = {}, {}
    for x, k in enumerate(keys):
        first.setdefault(k, x)
        require(last.get(k, x - 1) == x - 1, "blocks are intervals")
        last[k] = x
    flips = {}
    passed = 0
    cost = 0
    for k in first:
        inside = [x for x in range(first[k], last[k] + 1) if order[x] in D]
        near = sum(x - first[k] <= last[k] - x for x in inside)
        cost += sum(min(x - first[k], last[k] - x) for x in inside)
        flips[k] = (passed + near) % 2
        passed += len(inside)
    return flips, cost


def check_paths():
    rng = random.Random(4259)
    trials = 0
    unrestricted_fails = False
    for m, h, w, delta, eps in ((400, 1, 3, 8, .02), (401, 6, 2, 8, .04),
                                (601, 3, 3, 10, .03), (300, 25, 2, 4, .08),
                                (13, 2, 2, 2, .3), (12, 3, 2, 2, .3)):
        zones = make_zones(m, w, delta)
        for _ in range(12 if m > 100 else 300):
            pi = list(range(m))
            rng.shuffle(pi)
            D = set(rng.sample(pi, h))
            sigma = [g for g in pi if g not in D]
            for g in sorted(D):
                sigma.insert(rng.randrange(len(sigma) + 1), g)
            marked = {g for g in range(m) if rng.random() < eps}
            shift = [rng.random() for _ in range(m)]
            shift += [rng.random() for _ in zones]
            coins = {}
            owner, wrong, block_of = [], [], []
            for order in (pi, sigma):
                keys = []
                for x, (t, ref, p) in enumerate(references(order, zones, marked)):
                    B = zones[t][2]
                    u = shift[m + t] if ref == ("star", t) else shift[ref]
                    keys.append((ref, t, (2 * (x // 2) - p + int(B * u)) // B))
                flips, cost = block_flips(order, keys, D)
                for k in flips:
                    coins.setdefault(k, rng.randrange(2))
                own = [(coins[k] + flips[k] + x) % 2 for x, k in enumerate(keys)]
                require(all(own[2 * i] != own[2 * i + 1] for i in range(m // 2)),
                        "rank pairs split")
                before = edited_before(order, D)
                bad = {g for g, k in zip(order, keys) if (flips[k] - before[g]) % 2}
                require(len(bad - D) <= cost, "end cost inequality (2.1)")
                unrestricted_fails |= len(bad) > cost
                owner.append(dict(zip(order, own)))
                wrong.append(bad - D)
                block_of.append(dict(zip(order, keys)))
            for g in pi:
                if g not in D and block_of[0][g] == block_of[1][g] \
                        and g not in wrong[0] and g not in wrong[1]:
                    require(owner[0][g] == owner[1][g], "owners agree")
            trials += 1
    require(unrestricted_fails, "excluding edited goods in (2.1) is necessary")
    print("upper, sampled: %d coupled pairs" % trials)


# -------------------------------------------------------------- lower bound

def check_rotations():
    rng = random.Random(1)
    count = 0
    for _ in range(1500):
        W = rng.randrange(6, 30)
        N = rng.randrange(4, 9)
        h = rng.randrange(1, N // 2 + 1)
        m = 2 * N * W
        E = sorted(rng.sample(range(N), 2 * h))
        half = [rng.randrange(1, (W - 1) // 2 + 1) for _ in E]
        centre = [i * W + rng.randrange(v, W - v) for i, v in zip(E, half)]
        rho = list(range(m))
        for j in range(h):
            A, B = 2 * centre[2 * j], 2 * centre[2 * j + 1]
            for x in range(A + 1, B + 1):
                rho[x] = x - 1
            rho[A] = B
        require(sorted(rho) == list(range(m)), "rotation is a permutation")
        used = set()
        for j, (i, v, c) in enumerate(zip(E, half, centre)):
            width = 0
            for u in range(1, 2 * v + 1):
                x, y = (2 * c - u, 2 * c + u) if j % 2 == 0 else (2 * c + 1 - u, 2 * c + u)
                a, b = sorted((rho[x], rho[y]))
                require(not {x, y} & used, "comparisons are disjoint")
                used |= {x, y}
                require(i * W <= min(x, a) // 2 and max(y, b) // 2 <= i * W + W - 1,
                        "comparison stays in its bin")
                require((y - x + b - a) % 2 == 1, "parity flips")
                require(max(c - x // 2, c - a // 2, y // 2 - c, b // 2 - c) <= v
                        and x // 2 <= c <= y // 2 and a // 2 <= c <= b // 2, "window")
                width += y // 2 - x // 2 + b // 2 - a // 2
            require(width == 4 * v * v + v, "total width")
        for i in range(N):
            if i not in E and sum(e < i for e in E) % 2:
                for j in range(i * W, i * W + W - 1):
                    x, y = 2 * j + 1, 2 * j + 2
                    require(not {x, y} & used, "interior comparisons are disjoint")
                    used |= {x, y}
                    require((rho[x], rho[y]) == (2 * j, 2 * j + 1), "interior shift")
        count += 1
    print("lower, rotations: %d instances" % count)


def check_endpoint_average():
    """Bound (3.2) and the averaged endpoint payment for exact random word laws."""
    rng = random.Random(2)
    count = 0
    for _ in range(60):
        W = rng.randrange(3, 12)
        words = []
        for _ in range(rng.randrange(1, 6)):
            word, bit = [], rng.randrange(2)
            for _ in range(W):
                word += [bit, 1 - bit]
                bit ^= rng.random() < 0.15
            words.append(word)

        def s(x, y):
            return Q(sum(v[x] == v[y] for v in words), len(words))

        F = [Q(0)]
        for j in range(W - 1):
            F.append(F[-1] + s(2 * j + 1, 2 * j + 2))
        for x, y in itertools.combinations(range(2 * W), 2):
            require(abs(s(x, y) - ((y - x) % 2 == 0)) <= F[y // 2] - F[x // 2], "(3.2)")
        for v in range(1, (W - 1) // 2 + 1):
            for right in (0, 1):
                total = Q(0)
                for c in range(v, W - v):
                    for u in range(1, 2 * v + 1):
                        x, y = 2 * c + right - u, 2 * c + u
                        a, b = (x - 1, y) if right else (x, y - 1)
                        total += abs(s(x, y) - s(a, b))
                require(total / (W - 2 * v) >= 2 * v * (1 - (2 * v + 1) * F[-1] / (W - 2 * v)),
                        "averaged endpoint payment")
                count += 1
    print("lower, endpoint averages: %d windows" % count)


def check_charge():
    rng = random.Random(3)
    count = 0
    for _ in range(20000):
        W = rng.randrange(1, 3000)
        K = Q(rng.randrange(8, 400), 4)
        a = Q(rng.randrange(0, 4000), rng.randrange(1, 40))
        alpha = a + K
        two_l = 0 if alpha >= Q(W, 4) else 2 * math.floor(W / (4 * alpha))
        require(two_l <= W / (2 * K), "window size")
        beta = two_l * (1 - (two_l + 1) * a / (W - two_l)) if two_l else Q(0)
        require(max(beta, 0) >= (1 - 1 / K) * W / (4 * alpha) - 2, "charge lemma")
        count += 1
    print("lower, charge lemma: %d instances" % count)


def tent(P, b1, b2, A):
    """Exact integral of min(P, b1+s, b2+A-s) over [0, A]."""
    cuts = sorted({Q(0), A} | {p for p in (P - b1, A + b2 - P, (A + b2 - b1) / 2)
                               if 0 < p < A})
    value = [min(P, b1 + s, b2 + A - s) for s in cuts]
    return sum((value[i] + value[i + 1]) * (cuts[i + 1] - cuts[i]) / 2
               for i in range(len(cuts) - 1))


def check_optimization():
    rng = random.Random(5)
    count = 0
    for _ in range(500):
        h = rng.randrange(1, 4)
        J = rng.randrange(h + 1, 6)
        W = rng.randrange(1, 60)
        top = rng.choice((2, 10, 200))
        alpha = [Q(rng.randrange(1, 10 * top), 10) for _ in range(2 * J)]
        b = [W / (4 * x) for x in alpha]
        R2 = max(sum(b[i] for i in E)
                 + sum(sum(alpha[E[2 * j] + 1:E[2 * j + 1]]) for j in range(h))
                 for E in itertools.combinations(range(2 * J), 2 * h))
        mass = [alpha[2 * j] + alpha[2 * j + 1] for j in range(J)]
        light = set(sorted(range(J), key=lambda j: mass[j])[:h - 1])
        for mu in (max(mass), sorted(mass)[J // 2]):
            G = [j for j in range(J) if j not in light and mass[j] <= mu]
            if not G:
                continue
            gain = {j: W / (2 * mass[j]) for j in G}
            A = sum(mass[j] for j in G)
            left = {j: sum(mass[i] for i in G if i < j) for j in G}
            right = {j: sum(mass[i] for i in G if i > j) for j in G}
            P = max(gain.values())
            b1 = max(gain[j] - left[j] for j in G)
            b2 = max(gain[j] - right[j] for j in G)
            require(0 <= min(b1, b2) and max(b1, b2) <= P, "range of beta")
            Y = b1 + b2 + 2 * (h - 1) * P + A
            require(Y <= R2 + 2 * mu, "domino claim")
            require(Q(len(G) * W, 2) <= tent(P, b1, b2, A), "layer bound")
            require((2 * h - 1) * 2 * W * len(G) <= Y * Y, "domino conclusion")
            count += 1
    integrals = 0
    for _ in range(20000):
        h = rng.randrange(1, 9)
        P = Q(20)
        b1, b2 = (Q(rng.choice((0, rng.randrange(21)))) for _ in range(2))
        A = Q(rng.randrange(0, 80 * h), rng.randrange(1, 4))
        Y = b1 + b2 + 2 * (h - 1) * P + A
        require(4 * (2 * h - 1) * tent(P, b1, b2, A) <= Y * Y, "integral lemma")
        integrals += 1
    require(4 * tent(Q(20), Q(0), Q(0), Q(40)) == 40 ** 2, "equality case h=1")
    print("lower, optimization: %d domino systems, %d integrals" % (count, integrals))


def main():
    check_constants()
    check_exact_upper()
    check_paths()
    check_rotations()
    check_endpoint_average()
    check_charge()
    check_optimization()
    print("all checks passed")


if __name__ == "__main__":
    main()
