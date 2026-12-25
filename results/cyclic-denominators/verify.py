"""Exact finite witnesses and integer-grid checks of the continuous construction."""
from fractions import Fraction
from itertools import combinations_with_replacement
from pathlib import Path
from random import Random
from runpy import run_path

C = (2, 3, 4, 5, 6, 3)


def check(condition, *data):
    if not condition:
        raise ValueError(*data)


def geometric(i):
    n, r = divmod(i, 6)
    return C[r] * Fraction(2) ** n


def interior_table():
    mins = [8, 10, 11, 12, 9, 10, 12, 14, 16, 18, 12, 14]
    ties = {1: [-4, 0, 1, 5], 6: [0, 1, 5, 6], 7: [1, 2, 5, 6],
            8: [2, 3, 5, 6], 9: [-2, 3, 4, 5, 6, 11]}
    suffix = (3, 3, 3, 3, 3, 4, 6, 6, 6, 6, 6, 8)
    for d in range(12):
        costs = {u: geometric(u) + geometric(d-u) for u in range(d-17, 18)}
        val = min(costs.values())
        check(val * 2 == mins[d], "cost", d)
        if d in ties:
            check([u for u, v in costs.items() if v == val] == ties[d], "ties", d)
        check(min(geometric(i) for i in range(d+1, 18)) == suffix[d], "suffix", d)
        check(2 * suffix[d] >= val, "boundary", d)
    return len(mins)


def min_sums(word):
    out = {}
    for i, u in word.items():
        for j, v in word.items():
            out[i+j] = min(out.get(i+j, u+v), u+v)
    return out


def check_word(n):
    m = 1 << (n+6)
    a = {i: (0 if i < 0 else m if i > 6*n else C[i % 6] << (i//6))
         for i in range(-12, 6*n+7)}
    h = min_sums(a)
    check([h[t] for t in range(-24, 12)] ==
          [0]*23 + [2, 3, 3, 3, 3, 3, 4, 6, 6, 6, 6, 6, 7], "start")
    check([h[t] for t in range(12*n, 12*n+13)] ==
          [4 << n] + [m + (3 << (n-1))]*5 + [m + (2 << n)] + [2*m]*6, "end")
    rows = {
        -2: [0]*12,
        -1: [-5, -4, -3, -2, -1, 0, 1, 5, 5, 5, 5, 6],
        0: [-5, 5, 5, 5, -1, -1, 0, -4, -3, -2, -1, 5],
        n-1: [0, -4, -3, -2, -1, 0, 0, 2, 3, 4, 5, 6],
        n: [0, -1, -1, -1, -1, -1, 0],
    }
    middle = [0, -4, -3, -2, -1, 0, 0, 1, 5, -2, 5, 5]
    for t in range(-24, 12*n+7):
        l, d = divmod(t, 12)
        i = 6*l + rows.get(l, middle)[d]
        check(a[i] + a[t-i] == h[t] and a[i+6] + a[t-i] == h[t+6],
              "coverage", n, t, i)
    for r in range(6):
        vals = [a[i] for i in a if i % 6 == r]
        check(all(x+z >= 2*y for x, y, z in zip(vals, vals[1:], vals[2:])), "convex", r)
    return len(h)-6


def finite(n, q, target, original):
    length = 6*n
    if original:
        check(target == 1 and q >= 12*length)
        p = length+1
    else:
        check(q >= 24*length and -q//2 <= target < 0)
        p = next(t for t in [length, 2*length]
                 if not -2*target + 6*t <= q <= -2*target + 6*t + 6*length-6)
    a = {i: C[i % 6] << (i//6) for i in range(length)}
    h = min_sums(a)
    m = 1 << (n+7)
    one = 3*m
    low = [(0, 0)] + [(p+i, m+v) for i, v in a.items()] + [
        (target-2*p-t, m-v) for t, v in h.items()]
    f = [None]*q
    for x, value in low:
        for j, height in [(x, value), (target-x, one-value)]:
            check(f[j % q] is None, "sites overlap", n, q, j)
            f[j % q] = height
    f = [one//2 if x is None else x for x in f]
    check(min(f) == 0 and max(f) == one and f[0] == 0)
    for i, x in enumerate(f):
        check(x+f[(target-i) % q] == one)
        check(all(x+y >= f[(i+j) % q] for j, y in enumerate(f)), "subadditivity", i)
    for i, x in a.items():
        for j, y in a.items():
            if h[i+j] == x+y:
                check(f[p+i]+f[p+j]+f[(target-2*p-i-j) % q] == one)
    steps = [f[p+6*i+1]-f[p+6*i] for i in range(n)]
    deltas = [y-x for x, y in zip(steps, steps[1:])]
    check(deltas[0] == 1 and all(y == 2*x for x, y in zip(deltas, deltas[1:])))
    return q*q


def axis(q, target, j):
    """Heights at one of the two reflection axes, with a low interval if needed."""
    y, half = divmod(target+j*q, 2)
    if not half:
        return [(y, 30)], None
    k = next(k for k in [1, 2] if (target-j*q+1-2*k) % 4 == 0)
    v = (target-j*q+1-2*k)//4 % q
    check((y+2*v+k-target) % q == 0)
    z = [(y-1, 29 if k == 2 else 31), (y, 30), (y+1, 30),
         (y+2, 31 if k == 2 else 29)]
    for x in [v, v+1]:
        for w in [v, v+1]:
            check(dict(z)[(target-x-w) % q] >= 30)
    return z, v


def trial_layout(n, q, target, bands, seed):
    """Generate a fresh compact layout, transport parity and check all low labels."""
    rng = Random(seed)
    axes = [axis(q, target, j) for j in [0, 1]]
    b = 6*(q//6+2)-q
    w = q//6+2
    check(7 <= b <= 12)
    fixed = {"O": (-30, 30, 30, 30), "F": (target-30, target+30, 30, 30)}
    low = set()
    intended = set()
    mids = []

    def add(name, start, stop, l, r):
        j = start % q
        k = (target-stop) % q
        fixed[name] = (j, j+stop-start, l, r)
        fixed["~"+name] = (k, k+stop-start, 60-r, 60-l)
        low.add(name)

    for j, (points, v) in enumerate(axes):
        fixed[str(j)] = (*[p[0] for p in (points[0], points[-1])],
                         points[0][1], points[-1][1])
        if v is not None:
            add("V"+str(j), v, v+1, 15, 15)
            mids.append(v)
    p = rng.randrange(q)
    for r in range(6):
        x = rng.randrange(q)
        sites = (p+r*w, target-2*p-r*w, x, target-p-r*w-x)
        for tag, pos in zip("PRXY", sites):
            name = tag+str(r)
            left, right, first, last = bands[name]
            if tag in "PX":
                add(name, pos+left*b, pos+right*b, first, last)
            else:
                add(name, pos-right*b, pos-left*b, last, first)
        intended.add(tuple(sorted([f"P{r}", f"X{r}", f"Y{r}"])))
        for s in range(r+1):
            intended.add(tuple(sorted([f"P{r}", f"P{s}", f"R{(r+s)%6}"])))

    def phase(edge, right):
        return (edge[2+right]-edge[right]) % 2

    def dist(x, y):
        return min((x-y) % q, (y-x) % q)

    left, right = fixed["0"][0], fixed["1"][0]
    half = sorted((e[0], name) for name, e in fixed.items() if left <= e[0] <= right)
    check(half[0][1] == "0" and half[-1][1] == "1")
    flips = []
    for (_, before), (_, after) in zip(half, half[1:]):
        off = phase(fixed[before], 1)
        a, d = fixed[before][1], fixed[after][0]
        if d-a < 1000:
            return None
        if off != phase(fixed[after], 0):
            u = rng.randrange(a+350, d-350)
            u += (off-u) % 2
            flips.append(u)

    def required(t):
        image = t if left < t < right else (target-t) % q
        if not left < image < right:
            return None
        i = max(i for i, (x, _) in enumerate(half) if x < image)
        e = fixed[half[i][1]]
        return (phase(e, 1) + sum(e[1] < u < image for u in flips) + image-t) % 2

    for i, u in enumerate(flips):
        branch = rng.randrange(2)
        k = 2+(target-u+branch*q) % 2
        z = ((target-u-k+branch*q)//2) % q
        phase_z = required(z)
        if phase_z is None:
            return None
        if z % 2 != phase_z:
            u += 2
            z = (z-1) % q
        add("U"+str(i), u, u+1, 20, 20)
        add("Z"+str(i), z, z+2, 20, 20)
        intended.add((f"U{i}", f"Z{i}", f"Z{i}"))
        check((target-u-2*z) % q == k)
        for axis_length, other in [(1, (2, 2)), (2, (1, 2))]:
            for i0 in range(axis_length):
                check(any(k-i0-j-l in (1, 2) for j in range(other[0]) for l in range(other[1])))

    order = sorted(fixed, key=lambda t: fixed[t][0])
    consecutive = list(zip(order, order[1:]+order[:1]))
    for s, t in consecutive:
        stop = fixed[t][0] + (q if t == order[0] else 0)
        if stop - fixed[s][1] < 200:
            return None
        check((stop-fixed[s][1]+fixed[s][3]-fixed[t][2]) % 2 == 0, "gap parity", q, target, s, t)
    triples = 0
    for names in combinations_with_replacement(sorted(low), 3):
        triples += 1
        a = sum(fixed[tag][0] for tag in names)
        width = sum(fixed[tag][1]-fixed[tag][0] for tag in names)
        offset = (target-a+180) % q - 180
        if names in intended:
            check(0 <= offset <= width, "intended", names)
        elif offset <= width+180:
            return None
    if len(mids) == 2:
        for d in range(3):
            t = (target-sum(mids)-d) % q
            check(left+50 <= t <= right-50, "semicircle")
            if any(dist(t, a) < stop-a+60
                   for name, (a, stop, _, _) in fixed.items() if name != "F"):
                return None
    return triples, len(flips), len(mids)


def run():
    template = run_path(str(Path(__file__).with_name("layout.py")))
    print("Base table rows", interior_table())
    print("Verified transfer edges", sum(check_word(n) for n in range(8, 36)))
    cells = 0
    for n in [4, 5, 8]:
        cells += finite(n, 72*n, 1, True)
        for q in [144*n, 144*n+1]:
            for target in [-1, -2, -(q//3), -(q//2)]:
                cells += finite(n, q, target, False)
    print("Finite subadditivity inequalities", cells)
    print("Explicit layout certificate", template["verify"](template["TEMPLATE"]))
    totals = [0, 0, 0]
    layouts = 0
    for r in range(12):
        n = 8 + r % 5
        bands = template["interior"](n)
        q = 1200000000 + r
        for num, den, parity in [(1, 3, 0), (1, 2, 1), (2, 3, 1), (1, 64, r % 2), (63, 64, 1)]:
            target = q*num//den
            target += (parity-target) % 2
            for j in range(64):
                result = trial_layout(n, q, target, bands, q+target+731*j)
                if result is not None:
                    break
            check(result is not None, "no test layout", q, target)
            totals = [a+b for a, b in zip(totals, result)]
            layouts += 1
    print("Arbitrary-right-side layouts, triples, switches, half-grid axes", layouts, *totals)


if __name__ == "__main__":
    run()
