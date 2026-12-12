#!/usr/bin/env python3
"""Construct finite examples of the inputs of PowerConclusion.lean.

All costs are in units of 1/2000. A pair (a,b) denotes a + b*phi.
The tests are finite and do not establish the universal graph lemmas.
"""
from collections import Counter
from itertools import product


def require(ok, *data):
    if not ok:
        raise ValueError(*data)


def nonnegative(a, b):
    t = 2*a + b
    if t >= 0:
        return b >= 0 or t*t >= 5*b*b
    return b > 0 and 5*b*b >= t*t


def ge(x, y):
    return nonnegative(x[0] - y[0], x[1] - y[1])


def reserve(u, v, entry=False):
    low = (52000*u*u - 20000*u*v, -32000*u*u + 12000*u*v)
    if not nonnegative(*low):
        low = (0, 0)
    if not entry:
        return low
    alt = (20000*u*v + 32000*u*u, -12000*u*v - 20000*u*u)
    cap = (52*u*u, 0)
    high = cap if ge(alt, cap) else alt
    return high if ge(high, low) else low


def charge(j, p):
    return min(2000*p, max(0, 1000*(2*j+1) - 2000*p))


def modified(j, p):
    z = 2*j + 1
    return min(397*z, 1000*z - 1650*p, 2000*p)


def slack(j, s, y, b, cost):
    z = 2*j + 1

    def fits(retained, twice_allowance):
        a = 2*(b-retained)*z
        return nonnegative(12000*a + twice_allowance - 2*cost, -7000*a)

    first = (fits(1, 1000*z) or fits(2, 2000*z + 700*s)
             or fits(2, 1000*z + 4*min(397*z, 1000*z - 1650*s)))
    second = (5*y > z or fits(2, 1600*z + 4000*y)
              or fits(2, 2175*z + 700*y))
    return first and second


def rotate(root, i):
    return root[i:] + root[:i]


def repeat(root, length):
    return (root * (1 + length // len(root)))[:length]


def templates(factors, stats):
    groups = {}
    for level in factors[2:]:
        for word in level:
            for p in range(1, len(word)//2 + 1):
                if word[p:] == word[:-p]:
                    root = min(rotate(word[:p], i) for i in range(p))
                    groups.setdefault(root, []).append(word)
                    break
    ends = {}
    for root, words in groups.items():
        p = len(root)
        v, phase = next((j, i) for j in range(len(factors)-1) for i in range(p)
                        if repeat(rotate(root, i), j+1) not in factors[j+1])
        # Make the missing phase p-1. Each factor then has a slot (j,s).
        x = rotate(root, (phase+1) % p)
        require(p < v < len(factors)-1, "endpoint", root, v)
        require(repeat(rotate(x, p-1), v+1) not in factors[v+1], "missing", x)
        slots = set()
        for word in words:
            s = next(i for i in range(p) if rotate(x, i) == word[:p])
            j = 2*p + v - 1 - len(word)
            require(p <= j < v and s < min(p, j+1-p)
                    and repeat(rotate(x, s), len(word)) == word, "slot", x, word)
            slots.add((j, s))
        require(len(slots) == len(words), "collision", x)
        ends[root] = v
        stats["assigned factors"] += len(words)
    stats["classes"] += len(ends)
    return ends, sum(map(len, groups.values()))


def schedule(H, active, ends, b, costs, stats):
    seen = set()
    pairs = []
    for j in range(H):
        if b[j] == 1 and len(active[j]) == 2 and active[j] not in seen:
            pair = active[j]
            seen.add(pair)
            pairs.append(pair)

    def pay(a, v, start, finish):
        weight = sum((2*j+1)*b[j] for j in range(a, v))
        require(nonnegative(start[0] - finish[0] + 12000*weight - sum(costs[a:v]),
                            start[1] - finish[1] - 7000*weight), "payment", a, v)

    def gap(s, x, y, old, last=False):
        require(s <= x and (s == 0 or s >= 2), "gap", s, x)
        fresh = {root for root in ends if s <= len(root) < x}
        actual = retained = 0
        for j in range(s, x):
            live = active[j]
            require(live <= old | fresh, "class outside gap partition", j)
            actual += sum(charge(j, len(root)) for root in live & fresh)
            retained += sum(modified(j, len(root)) for root in live & fresh)
            require(actual <= retained, "cumulative comparison", s, j)
            cost = sum((charge if root in old else modified)(j, len(root)) for root in live)
            require(slack(j, s, y, b[j], cost), "slack alternatives", j, s, y)
        stats["nonempty gaps" if x > s else "empty gaps"] += 1
        pay(s, x, incoming, (0, 0) if last else reserve(x, y, True))

    s = previous = 0
    old = frozenset()
    incoming = (0, 0)
    for pair in pairs:
        y, x = sorted(map(len, pair))
        require(previous <= y and (y + previous <= s or s + previous <= x),
                "transfer", s, previous, x, y)
        if s > 0 and y >= s:
            stats["both classes new"] += 1
            I = (12*s+5)//10
            if 5*x > 6*s and 5*I < 6*s:
                stats["rounded down"] += 1
        gap(s, x, y, old)
        v = min(H, x+y)
        for j in range(x, v):
            allowance = charge(j, x) + charge(j, y) + 500*(b[j]-1)*(2*j+1)
            require(1 <= b[j] and costs[j] <= allowance, "pair", j, x, y)
        truncated = v < x+y
        incoming = (0, 0) if truncated else reserve(x+y, y)
        pay(x, v, reserve(x, y, True), incoming)
        stats["truncated stages" if truncated else "full stages"] += 1
        if truncated:
            require(pair == pairs[-1], "stage after truncation")
            return
        s, previous, old = v, y, pair
    gap(s, H, H, old, True)


def ending(h, n, a, d, ends, costs, stats):
    remaining = sorted((v, len(root)) for root, v in ends.items() if h < v)
    require(len(remaining) <= 2, "tail size", remaining)
    stats[("empty tail", "single tail", "paired tail")[len(remaining)]] += 1
    if not remaining:
        require(not any(costs[h:]), "empty tail")
    elif len(remaining) == 1:
        v, p = remaining[0]
        require(p <= d and v <= a, "sole survivor", h, a, d, p, v)
        if h < p:
            stats["delayed survivors"] += 1
        for j in range(h, n+1):
            require(costs[j] <= (charge(j, p) if j < a else 0), "sole bound", j)
    else:
        (k, q), (v, p) = remaining
        require(h <= k and 2*k <= a+h and v <= a+h-k and p+q <= h, "pair end")
        stats["tied expiries"] += int(k == v)
        for j in range(h, n+1):
            bound = 2000*h if j < k else charge(j, p) if j < a+h-k else 0
            require(costs[j] <= bound, "two survivors", j, remaining)


def check(w, stats):
    n = len(w)
    N = n+1
    factors = [{w[i:i+j] for i in range(N-j)} for j in range(N+1)]
    ends, count = templates(factors, stats)
    C = list(map(len, factors))
    b = [C[j+1]-C[j] for j in range(N)]
    active = [frozenset(x for x, e in ends.items() if len(x) <= j < e) for j in range(N)]
    costs = [sum(charge(j, len(x)) for x in roots) for j, roots in enumerate(active)]
    H = next(j for j in range(N) if b[j] <= 0 or
             (b[j] == 1 and len(active[j]) == 2 and sum(map(len, active[j])) <= j))
    D, A = C[H], N-C[H]
    for j in range(N):
        require(len(active[j]) <= b[j]+1, "rank", j)
        if b[j] < 0:
            require(not any(active[j:]), "disappearance", j)
    require(all(b[j] >= 1 for j in range(H)), "prefix")
    if 3*D < N:
        stats["small D"] += 1
    else:
        stats["large D"] += 1
    # Exercise every prefix, even if the area estimate already suffices.
    schedule(H, active, ends, b, costs, stats)
    if 3*D <= N:
        ending(H, n, A, D, ends, costs, stats)
    require(nonnegative(-14*sum(costs), 2000*N*N), "midpoints")
    require(2000*count <= sum(costs) + 1000*(n-C[1]), "rounding")
    require(nonnegative(7*(n-C[1]) - 14*count, N*N), "upper bound")
    stats["words"] += 1


def shapes(prefix="", letters=0):
    # Restricted growth strings enumerate all words up to letter renaming.
    yield prefix
    if len(prefix) < 8:
        for i in range(letters+1):
            yield from shapes(prefix + chr(97+i), max(letters, i+1))


def examples():
    yield from shapes()
    # Consecutive stages with both periods new, including the rounded-down cut.
    yield "1001001010010101001"
    yield "010010101001010010010"
    yield "010010010101001010100101001010010100101001010010"
    yield "00100010001001001000100100100010010001001000100100010010001001000100"
    for n in range(9, 14):
        for rest in product("ab", repeat=n-1):
            yield "a" + "".join(rest)
    a, b = "a", "ab"
    for _ in range(8):
        a, b = b, b+a
        if len(b) > 10:
            yield b
            yield b+b
    for period in ("a", "ab", "aab", "aabb", "abac", "aabab", "ababbab"):
        yield period*7
        yield period*4 + period[::-1]*4


def main():
    stats = Counter()
    for word in examples():
        try:
            check(word, stats)
        except ValueError as error:
            raise ValueError(word, *error.args) from error
    for key in ("full stages", "truncated stages", "empty gaps", "nonempty gaps",
                "delayed survivors", "tied expiries", "small D", "large D",
                "both classes new", "rounded down"):
        require(stats[key] > 0, "untested case", key)
    for key in sorted(stats):
        print(key, stats[key])


if __name__ == "__main__":
    main()
