"""Exact finite tests of the subgroup series by direct translational tilings.

The first uncovered cell determines the next rectangle uniquely once a
center is specified. The cover search has no input from the series.
"""
from collections import Counter
from functools import lru_cache
from itertools import product
from math import gcd


def require(test, *detail):
    if not test:
        raise ArithmeticError(detail)


def bits(xs):
    out = 0
    for x in xs:
        out |= 1 << x
    return out


def positions(mask):
    while mask:
        lo = mask & -mask
        yield lo.bit_length() - 1
        mask -= lo


def inside(a, b):
    return a & ~b == 0


class Abelian:
    def __init__(self, orders):
        self.orders = orders
        self.cyclic = all(gcd(x, y) == 1 for i, x in enumerate(orders) for y in orders[i+1:])
        self.points = tuple(product(*(range(n) for n in orders)))
        self.ids = {x: i for i, x in enumerate(self.points)}
        self.n = len(self.points)
        self.top = (1 << self.n) - 1
        self.plus = tuple(
            tuple(self.ids[tuple((a+b) % n for a, b, n in zip(x, y, orders))]
                  for y in self.points)
            for x in self.points)
        self.neg = tuple(row.index(0) for row in self.plus)
        self.shift = lru_cache(maxsize=4096)(lambda a, g: bits(
            self.plus[g][x] for x in positions(a)))
        self.lines = []
        for x in range(self.n):
            y, line = x, 1
            while y:
                line |= 1 << y
                y = self.plus[x][y]
            self.lines.append(line)
        groups, queue = {1}, [1]
        for h in queue:
            for line in set(self.lines):
                if inside(line, h):
                    continue
                k = self.spread(h, line)
                if k not in groups:
                    groups.add(k)
                    queue.append(k)
        self.groups = sorted(groups, key=lambda h: (h.bit_count(), h))
        self.super = {h: tuple(k for k in self.groups if k != h and inside(h, k))
                      for h in self.groups}
        self.reps = {h: tuple((self.shift(h, x) & -self.shift(h, x)).bit_length()-1
                              for x in range(self.n)) for h in self.groups}

    def spread(self, a, h):
        if h.bit_count() > a.bit_count():
            h, a = a, h
        out = 0
        for y in positions(h):
            out |= self.shift(a, y)
        return out

    def periods(self, a):
        return bits(x for x in positions(a) if self.shift(a, x) == a)

    def encode(self, coords):
        return bits(self.ids[tuple(x % n for x, n in zip(p, self.orders))] for p in coords)

    def through_zero(self, a, h, universe=None):
        # Both inputs are full inverse images and contain zero.
        if universe is None:
            universe = self.top
        require(a & 1 and h & 1 and self.spread(a, h) == a, a, h)
        require(inside(a, universe) and universe in self.reps, universe)
        if universe.bit_count() % a.bit_count():
            return ()
        rep = self.reps[h]
        points = tuple(positions(a))
        covers = []

        def visit(filled, centers):
            if filled == universe:
                covers.append(centers)
                return
            unfilled = universe ^ filled
            cell = (unfilled & -unfilled).bit_length()-1
            for c in sorted({rep[self.plus[cell][self.neg[x]]] for x in points}):
                tile = self.shift(a, c)
                if tile & filled == 0:
                    visit(filled | tile, centers | self.shift(h, c))

        visit(a, h)
        require(len(set(covers)) == len(covers), a, h)
        return tuple(covers)

    def test(self, a, totals):
        require(a & 1, a)
        top = self.top
        gen = not any(h != top and inside(a, h) for h in self.groups)
        spread = {h: self.spread(a, h) for h in self.groups}
        steps = {h: b.bit_count() // h.bit_count() for h, b in spread.items()}
        phase = {h: self.periods(b) for h, b in spread.items()}
        covers = {h: self.through_zero(b, h) for h, b in spread.items()}
        counts = {h: len(f) for h, f in covers.items()}
        shared = {}
        for h, family in covers.items():
            j = top
            for b in family:
                j &= self.periods(b)
                require(b.bit_count() * steps[h] == self.n, h, b)
            shared[h] = j
        detail = (self.orders, a)
        totals["sets"] += 1
        totals["generated"] += gen
        totals["covers"] += counts[1]

        def factor(k, l):
            require(counts[l], detail, k, l)
            return (l.bit_count() // k.bit_count()) ** (self.n // spread[l].bit_count()-1)

        for h in self.groups:
            if counts[h]:
                require(steps[h] == steps[shared[h]], detail, h)
            for k in self.super[h]:
                if steps[h] == steps[k]:
                    stable = {b for b in covers[h] if self.spread(b, k) == b}
                    require(stable == set(covers[k]), detail, h, k)
                    require((counts[h] == counts[k]) == inside(k, shared[h]), detail, h, k)
                    for t in self.super[h]:
                        if not inside(t, phase[h]):
                            continue
                        s = self.spread(k, t)
                        require(k & t == h and phase[s] == phase[k] and steps[s] == steps[t],
                                detail, h, k, t)
                        if counts[k]:
                            r = t.bit_count() // h.bit_count()
                            d = k.bit_count() // h.bit_count()
                            q = self.n // spread[s].bit_count()
                            require(counts[h] >= r ** ((d-1)*q) * counts[k], detail, h, t, k)
                            totals["squares"] += 1
                if inside(k, phase[h]):
                    if counts[k]:
                        require(counts[h] == factor(h, k) * counts[k] and shared[h] == h,
                                detail, h, k)
                    else:
                        require(not counts[h], detail, h, k)
                    totals["periods"] += 1

        @lru_cache(None)
        def tails(h, minimal):
            if h == top:
                return (((), 1),)
            options = tuple(k for k in self.super[h] if steps[k] == steps[h] and phase[k] != k)
            out = []
            for k in options:
                if minimal and any(u != k and inside(u, k) for u in options):
                    continue
                ends = (phase[k],) if minimal else self.super[k]
                for l in ends:
                    if not inside(l, phase[k]):
                        continue
                    for suffix, value in tails(l, minimal):
                        out.append(((k, l) + suffix, factor(k, l) * value))
            return tuple(out)

        def all_series(minimal):
            out = {}
            for h in self.groups:
                if not inside(h, phase[1]) or (minimal and h != phase[1]):
                    continue
                for tail, value in tails(h, minimal):
                    out[(h,) + tail] = factor(1, h) * value
            return out

        series = all_series(False)
        totals["series"] += len(series)
        full = {p for p in series if p[0] == phase[1]
                and all(phase[k] == l for k, l in zip(p[1::2], p[2::2]))}
        families = {}
        for p, w in series.items():
            kept = covers[1]
            for h, k in zip(p[0::2], p[1::2]):
                kept = tuple(b for b in kept if self.spread(b, h) == self.spread(b, k))
            require(len(kept) == w, detail, p, len(kept), w)
            families[p] = frozenset(kept)
            for h, k in zip(p[0::2], p[1::2]):
                common = top
                for b in kept:
                    common &= self.periods(self.spread(b, h))
                require(common == k, detail, "tail", p, h, k, common)
                totals["kernel_tests"] += 1
        exact = {p for p, w in series.items() if w == counts[1]}

        h = phase[1]
        walk = (h,)
        while h != top:
            k = shared[h]
            l = phase[k]
            if k == h or k == l:
                walk = None
                break
            walk += (k, l)
            h = l
        require(exact == ({walk} if walk else set()), detail, exact, walk)
        if walk:
            totals["sharp"] += 1
            require(gen and walk in full, detail, walk)
            for p in full:
                require(len(p) <= len(walk) and all(inside(u, v) for u, v in zip(walk, p)),
                        detail, p, walk)
            for p, w in series.items():
                if p != walk:
                    require((3 if self.cyclic else 2) * w <= counts[1], detail, p, walk)
                    require(counts[1] % w == 0, detail, "divisibility", p, walk)
                    totals["gaps"] += 1
        if gen:
            restricted = all_series(True)
            best = max(series.values(), default=0)
            require(max(restricted.values(), default=0) == best, detail, best)
            require(all(p in restricted for p in series if series[p] == best), detail)
            totals["pruned"] += len(series) - len(restricted)
            maximal = {p for p in series if not any(families[p] < f for f in families.values())}
            require(maximal == set(restricted), detail, "maximal", maximal, restricted)
            require(len({families[p] for p in maximal}) == len(maximal), detail, "repeated")
            totals["maximal"] += len(maximal)
            if series:
                a_size = a.bit_count()
                n = self.n // a_size
                gains = {c ** ((d-1)*e)
                         for c in range(2, a_size+1) if a_size % c == 0
                         for d in range(2, n+1) if n % d == 0
                         if not self.cyclic or gcd(c, d) == 1
                         for e in range(1, n // d + 1) if n % (d*e) == 0}
                for p in set(series) - maximal:
                    w = series[p]
                    require(any(families[p] < families[r] and series[r] % w == 0
                                and series[r] // w in gains for r in series),
                            detail, "exchange", p)
                    require(any(families[p] < families[r] and series[r] % w == 0
                                for r in maximal), detail, "end of exchange", p)
                    totals["strict_extensions"] += 1
        else:
            # Rebuild the series inside the generated subgroup.  Its
            # optimal lift also depends on how that subgroup sits in G.
            d = next(h for h in self.groups if inside(a, h))
            r = self.n // d.bit_count()
            m = a.bit_count()
            nd = len(self.through_zero(a, 1, d))
            require(counts[1] == m ** (r-1) * nd ** r, detail, "proper count", d)
            totals["proper"] += 1
            primes = [p for p in range(2, m+1) if m % p == 0
                      and all(p % u for u in range(2, p))]
            multiples = {p: self.encode(tuple(p*x for x in v) for v in self.points)
                         for p in primes}

            def local_factor(k, l):
                require(d.bit_count() % spread[l].bit_count() == 0, detail, k, l)
                return (l.bit_count() // k.bit_count()) ** (
                    d.bit_count() // spread[l].bit_count()-1)

            def local(h, last):
                if h == d:
                    yield last, 1
                    return
                for k in self.super[h]:
                    if not inside(k, d) or steps[k] != steps[h]:
                        continue
                    for l in self.super[k]:
                        if inside(l, phase[k]):
                            for terminal, val in local(l, k):
                                yield terminal, val * local_factor(k, l)

            possible = []
            for h in self.groups:
                if inside(h, phase[1]):
                    for terminal, val in local(h, 1):
                        for p in primes:
                            if not inside(d, self.spread(terminal, multiples[p])):
                                total = (m // p) ** (r-1) * (local_factor(1, h) * val) ** r
                                possible.append(total)
                                totals["lifts"] += 1
            wg = max(series.values(), default=0)
            require(max(possible, default=0) == wg, detail, "proper maximum", d, wg, possible)
            require(wg * 2 ** (r-1) <= counts[1], detail, "proper gap", d)
            for path, val in series.items():
                if val == wg:
                    require(all(inside(h, d) for h in path[:-2]), detail, "early exit", path)
                    require(self.n // path[-2].bit_count() in primes, detail, "last", path)
                    totals["proper_maximizers"] += 1
            if nd and not possible:
                totals["proper_obstructions"] += 1
        tails.cache_clear()
        return counts[1], sorted(series.values()), len(exact)


def main():
    totals = Counter()
    for orders in [(1,), (2,), (3,), (4,), (2, 2), (5,), (6,), (7,), (8,), (2, 4),
                   (2, 2, 2), (9,), (3, 3), (10,), (11,), (12,), (2, 6)]:
        group = Abelian(orders)
        for a in range(1, group.top+1, 2):
            group.test(a, totals)
        group.shift.cache_clear()
    for orders, radii, expected in [
            ((9, 25), (1, 2), (105, [1, 25, 81], 0)),
            ((6, 2), (1, 1), (2, [1, 1, 2], 1)),
            ((10, 3), (2, 1), (3, [1, 3], 1)),
            ((27, 2), (1, 1), (256, [1, 4, 256], 1)),
            ((15, 3), (2, 1), (9, [1, 1, 1, 9], 1)),
            ((21, 2), (3, 1), (4, [1, 4], 1))]:
        group = Abelian(orders)
        step = group.encode(product(*(range(-r, r+1) for r in radii)))
        got = group.test(step, totals)
        require(got == expected, orders, got, expected)
        print(orders, got)
        group.shift.cache_clear()
    print(dict(sorted(totals.items())))


if __name__ == "__main__":
    main()
