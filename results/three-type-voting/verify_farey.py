"""Exact finite checks of three complete voter boxes (Python 3.10+).

No external packages, floating point, optimization oracle, or assertions.
Every physical profile is enumerated. Integer minimality is certified against
all quotas by exhausting bounded nonnegative integral tight-row slacks.
"""
from fractions import Fraction as F
from itertools import product
from math import gcd, lcm
from functools import reduce
from time import process_time
import json
import sys

# basis maps ORIGINAL translated physical coordinates to (x,p,q).
# low/high are SIGNED physical bounds; sign converts them to original axes.
EXAMPLES = (
    dict(name="composite_8", a=3, b=5, sign=-1,
         basis=((3, 8, 17), (26, 69, 146), (11, 29, 62)),
         low=(-8, -14, -8), high=(37, 3, 0), minimum=(17, 45, 96)),
    dict(name="prime_5_nontrivial", a=2, b=3, sign=1,
         basis=((3, 7, 8), (11, 26, 30), (10, 24, 27)),
         low=(-5, -7, -6), high=(14, 1, 1), minimum=(14, 33, 38)),
    dict(name="prime_5_extra_m", a=2, b=3, sign=-1,
         basis=((3, 7, 8), (16, 37, 42), (20, 46, 53)),
         low=(-5, -12, -10), high=(25, 1, 1), minimum=(22, 51, 58)),
)


def require(condition, message):
    if not condition:
        raise ValueError(message)


def dot(a, b):
    return sum(x*y for x, y in zip(a, b))


def mv(matrix, v):
    return tuple(dot(row, v) for row in matrix)


def det(a):
    return (a[0][0]*(a[1][1]*a[2][2]-a[1][2]*a[2][1])
            - a[0][1]*(a[1][0]*a[2][2]-a[1][2]*a[2][0])
            + a[0][2]*(a[1][0]*a[2][1]-a[1][1]*a[2][0]))


def inverse(a):
    d = det(a)
    require(d != 0, "singular matrix")
    return tuple(tuple(F((-1)**(i+j) * det2(a, j, i), d)
                       for j in range(3)) for i in range(3))


def det2(a, i, j):
    b = [[a[r][s] for s in range(3) if s != j]
         for r in range(3) if r != i]
    return b[0][0]*b[1][1] - b[0][1]*b[1][0]


def integral(v):
    return all(F(x).denominator == 1 for x in v)


def check(ex):
    name, a, b, sign = (ex[k] for k in ("name", "a", "b", "sign"))
    d = a+b
    require(a >= 2 and b >= 2 and gcd(a, b) == 1, "mixed residues")
    b1 = pow(a, -1, b)
    a1 = (a*b1-1)//b
    a2, b2 = a-a1, b-b1
    require(min(a1, b1, a2, b2) > 0 and a2*b1-a1*b2 == 1, "parents")
    basis = ex["basis"]
    require(abs(det(basis)) == 1, "unimodular coordinate map")
    transform = inverse(basis)
    lo = tuple(min(sign*l, sign*h) for l, h in zip(ex["low"], ex["high"]))
    hi = tuple(max(sign*l, sign*h) for l, h in zip(ex["low"], ex["high"]))
    size = tuple(h-l for l, h in zip(lo, hi))
    origin = tuple(-l for l in lo)
    normal = tuple(basis[0][i]+(a1+b1)*basis[1][i]
                   +(a2+b2)*basis[2][i] for i in range(3))
    w = tuple(F(n, d) for n in normal)
    require(reduce(gcd, normal) == 1 and lcm(*(v.denominator for v in w)) == d,
            "primitive normal/exact denominator")
    require(min(w) >= 1, "real positive weights")
    M = tuple(mv(transform, row) for row in
              ((0, 1, 1), (1, 1+b2, 1-b1), (1, 1-a2, 1+a1)))
    require(all(integral(row) for row in M) and abs(det(M)) == d, "tight matrix")
    C = inverse(M)
    require(all(v >= 0 for row in C for v in row), "nonnegative inverse")
    require(mv(M, w) == (1, 1, 1), "tight winners")
    for j, residue in enumerate((1, a, b)):
        require(integral(tuple(C[i][j]-residue*w[i] for i in range(3))),
                "inverse-column residue")

    quota = d + dot(normal, origin)
    states, winners, losers, positive = {}, [], [], []
    for profile in product(*(range(n+1) for n in size)):
        t = tuple(v-o for v, o in zip(profile, origin))
        score = dot(normal, t)
        require(score <= 0 or score >= d, "MARGIN HOLE: " + str(profile))
        win = score >= d
        states[profile] = win
        (winners if win else losers).append(profile)
        x, p, q = mv(basis, t)
        require(win == (x > 0 or (x == 0 and p >= 1 and q >= 1)), "classification")
        require(win or (p <= 0 and q <= 0), "loser quadrant")
        if x > 0:
            positive.append((x, p, q, profile))
    require(not states[origin], "losing translated origin")
    for row in M:
        point = tuple(int(v+o) for v, o in zip(row, origin))
        require(states.get(point) is True, "tight winner outside box")
    require(max(dot(normal, p) for p in losers) == quota-d, "real losing cut")
    require(min(dot(normal, p) for p in winners) == quota, "real winning cut")

    # Each cut is the first winning third-coordinate count; size[2]+1 means none.
    cuts = []
    for i, j in product(range(size[0]+1), range(size[1]+1)):
        cut = next((k for k in range(size[2]+1) if states[i, j, k]), size[2]+1)
        require(all(states[i, j, k] == (k >= cut) for k in range(size[2]+1)), "cut")
        cuts.append(cut)
    pivots, strict = [], []
    for i in range(3):
        witness = next((p for p in losers if p[i] < size[i] and
                        states[tuple(v+(k == i) for k, v in enumerate(p))]), None)
        require(witness is not None, "dummy type")
        pivots.append(witness)
    for i, j in ((0, 1), (0, 2), (1, 2)):
        witness = None
        for p in states:
            if p[i] == size[i] or p[j] == size[j]:
                continue
            vi = states[tuple(v+(k == i) for k, v in enumerate(p))]
            vj = states[tuple(v+(k == j) for k, v in enumerate(p))]
            require((int(vi)-int(vj))*(normal[i]-normal[j]) >= 0, "desirability")
            if vi != vj:
                witness = p
        require(witness is not None, "merged types")
        strict.append((i, j, witness))

    m = 1+max((-p)//x for x, p, q, profile in positive)
    n = 1+max((-q)//x for x, p, q, profile in positive)
    require(m >= a2 and n >= b1, "parent lower bounds")
    U = tuple(p+m*x for x, p in zip(basis[0], basis[1]))
    V = tuple(q+n*x for x, q in zip(basis[0], basis[2]))
    require(all(u <= v for u, v in zip(U, V)) or
            all(v <= u for u, v in zip(U, V)), "incomparable candidates")
    minimum = tuple(min(u, v) for u, v in zip(U, V))
    require(minimum == ex["minimum"] and integral(minimum), "expected integer weights")
    def extrema(weight):
        return (max(dot(weight, p) for p in losers),
                min(dot(weight, p) for p in winners))
    for weight in (U, V, minimum):
        lose, win = extrema(weight)
        require(lose == dot(weight, origin) and win == lose+1, "integer quota/gap")

    # Any integer representation z, with ANY feasible quota, has Mz >= 1:
    # subtract the losing origin from each of the three tight winners.
    # Hence s=Mz-1 is a nonnegative integer triple and z=w+C*s.
    # If z[j] < minimum[j], strict positivity bounds each slack separately.
    slack_counts, rejected, boxes, examined, witnesses = [], [], [], [], []
    for j in range(3):
        room = F(minimum[j]-1)-w[j]
        if room < 0:
            slack_counts.append(0)
            rejected.append(0)
            boxes.append(None)
            examined.append(0)
            witnesses.append([])
            continue
        require(all(v > 0 for v in C[j]), "unbounded slack: certificate unavailable")
        bounds = [int(room//C[j][i]) for i in range(3)]
        boxes.append(bounds)
        count = bad = total = 0
        failures = []
        for slack in product(*(range(bound+1) for bound in bounds)):
            total += 1
            z = tuple(w[k]+dot(C[k], slack) for k in range(3))
            if z[j] >= minimum[j] or not integral(z):
                continue
            count += 1
            z = tuple(map(int, z))
            require(mv(M, z) == tuple(s+1 for s in slack), "slack inverse")
            lose, win = extrema(z)
            require(win-lose < 1, "SMALLER FEASIBLE INTEGER WEIGHT: " + str(z))
            failures.append(dict(weight=z, slack=slack,
                                 loser=max(losers, key=lambda p: dot(z, p)),
                                 winner=min(winners, key=lambda p: dot(z, p)),
                                 losing_score=lose, winning_score=win))
            bad += 1
        slack_counts.append(count)
        rejected.append(bad)
        examined.append(total)
        witnesses.append(failures)

    return dict(name=name, a=a, b=b, denominator=d, sizes=size, profiles=len(states),
                original_losing_origin=origin, normal=normal, numerator_quota=quota,
                real_weights=list(map(str, w)), parents=((a1, b1), (a2, b2)),
                tight_difference_rows=[[int(v) for v in row] for row in M],
                nonnegative_inverse=[[str(v) for v in row] for row in C],
                winners=len(winners), losers=len(losers), cuts=cuts,
                pivots=pivots, strict_type_witnesses=strict, m=m, n=n, U=U, V=V,
                m_witness=next((x, p, q, profile) for x, p, q, profile in positive
                               if 1+(-p)//x == m),
                n_witness=next((x, p, q, profile) for x, p, q, profile in positive
                               if 1+(-q)//x == n),
                integer_minimum=minimum, integer_quota=extrema(minimum)[1],
                slack_upper_bounds=boxes, slack_triples_examined=examined,
                integral_slack_candidates=slack_counts, infeasible_candidates=rejected,
                infeasibility_witnesses=witnesses)


if __name__ == "__main__":
    started = process_time()
    for example in EXAMPLES:
        print(json.dumps(check(example), sort_keys=True), flush=True)
    print("PASS: exhaustive boxes and finite integer-minimum certificates", flush=True)
    print(f"cpu_seconds={process_time()-started:.6f}", file=sys.stderr)
