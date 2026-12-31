"""Compare joint-period and counting algorithms with direct exact covers and series."""
from collections import Counter
from itertools import combinations, product
from math import gcd
from pathlib import Path
from runpy import run_path

base = run_path(str(Path(__file__).with_name("check_maximal.py")))
Abelian, inside, require, positions, bits = (
    base[key] for key in ("Abelian", "inside", "require", "positions", "bits"))
lengths = (1, 2, 3, 5)
zero = ((0,)*len(lengths), 0, 0)
unit = ((1,)*len(lengths), 1, 1)


def mobius(g):
    out = {}
    for h in g.groups:
        out[h, h] = 1
        for k in g.super[h]:
            out[h, k] = -sum(out[h, j] for j in g.groups
                             if j != k and inside(h, j) and inside(j, k))
    return out


def signed(items, stats):
    terms = [(c, row) for c, row in items if c and row[1]]
    if not terms:
        return zero
    vals = tuple(sum(c * row[0][i] for c, row in terms) for i in range(len(lengths)))
    w = max(row[1] for c, row in terms)
    wins = sum(c * row[2] for c, row in terms if row[1] == w)
    require(wins > 0 and all(all(x >= y for x, y in zip(vals, row[0]))
                            for _, row in terms), terms, vals, w, wins)
    stats["signed"] += 1
    stats["leading_subtractions"] += any(c < 0 and row[1] == w for c, row in terms)
    return vals, w, wins


def algorithm(g, mu, size, stats):
    # Only subgroup containment, subgroup orders and tile image sizes here.
    f, top = {}, g.top
    for h in reversed(g.groups):
        c = h.bit_count()
        cells = size[h] * c
        for k in (h,) + g.super[h]:
            if k.bit_count() * size[k] != g.n or g.n % cells:
                f[h, k] = zero
                continue
            if h == k:
                f[h, k] = unit
                continue
            between = [i for i in g.super[h] if inside(i, k)]
            t = max([h] + [i for i in between if size[i] * i.bit_count() == cells],
                    key=int.bit_count)
            if t != h:
                d = (t.bit_count() // c)**(g.n // cells - 1)
                values, w, count = f[t, k]
                f[h, k] = tuple(x * d**q for x, q in zip(values, lengths)), w*d, count
            else:
                f[h, k] = signed(((-mu[h, i], f[i, k]) for i in between
                                  if size[i] == size[h]), stats)
    result = unit if size[1] == g.n else signed(
        ((-mu[k, top], f[1, k]) for k in g.groups if k != top), stats)
    return result, f[1, top]


def direct_powers(families):
    # Powers commute with intersections, so compute the union by inclusion-exclusion.
    counts = Counter()
    for f in sorted(set(families), key=int.bit_count, reverse=True):
        delta = Counter({f: 1})
        for old, c in counts.items():
            if old & f:
                delta[old & f] -= c
        counts.update(delta)
        counts = Counter({x: c for x, c in counts.items() if c})
    values = tuple(sum(c * f.bit_count()**q for f, c in counts.items()) for q in lengths)
    best = max(map(int.bit_count, families), default=0)
    winners = {f for f in families if f.bit_count() == best}
    require(len(winners) == sum(f.bit_count() == best for f in families), "optimizer tie")
    return values, best, len(winners)


def helly_bound(g):
    primes = [p for p in range(2, g.n+1)
              if g.n % p == 0 and all(p % j for j in range(2, p))]
    return sum(gcd(p, n) == p for p in primes for n in g.orders)


def test(g, mu, tile, stats):
    detail = g.orders, tile
    top = g.top
    spread = {h: g.spread(tile, h) for h in g.groups}
    period = {h: g.periods(x) for h, x in spread.items()}
    size = {h: x.bit_count() // h.bit_count() for h, x in spread.items()}
    result, whole = algorithm(g, mu, size, stats)
    codes = g.through_zero(tile, 1)
    generated = all(h == top or not inside(tile, h) for h in g.groups)
    stats["tiles_tested"] += 1
    stats["codes"] += len(codes)
    if generated:
        require(result == whole, detail, "generation", result, whole)

    def tails(h):
        if h == top:
            yield ()
        for k in g.super[h]:
            if size[k] == size[h]:
                for l in g.super[k]:
                    if inside(l, period[k]):
                        for tail in tails(l):
                            yield (k, l) + tail

    images = [{h: g.spread(b, h) for h in g.groups} for b in codes]
    families = {}
    for start in g.groups:
        if inside(start, period[1]):
            for tail in tails(start):
                s = (start,) + tail
                families[s] = bits(i for i, row in enumerate(images)
                                   if all(row[h] == row[k]
                                          for h, k in zip(s[::2], s[1::2])))
                require(families[s], detail, "empty", s)
    answer = direct_powers(tuple(families.values()))
    require(answer == result, detail, "tuples", answer, result)
    stats["series"] += len(families)
    stats["multiplicity"] += result[2] > 1
    if not codes:
        return
    fixed = [h for h in g.groups if h != top and period[h] == h]
    periods = [{h: g.periods(row[h]) for h in fixed} for row in images]
    bound = helly_bound(g)
    full = (1 << len(codes)) - 1

    def compare(x):
        j = tuple(positions(x))
        ok = [s for s, f in families.items() if inside(x, f)]
        s = next(h for h in g.groups if all(inside(codes[i], h) for i in j))
        obstruction = False
        for h in fixed:
            meet = top
            for i in j:
                meet &= periods[i][h]
            if meet == h:
                obstruction = True
                break
        criterion = tile == top or (s != top and not obstruction)
        require(bool(ok) == criterion, detail, j, s, obstruction)
        if ok and tile != top:
            require(all(inside(s, seq[-2]) for seq in ok)
                    and any(s == seq[-2] for seq in ok), detail, j, s, ok)
        if not ok:
            witness = x
            for i in j:
                y = witness ^ (1 << i)
                if y and not any(inside(y, f) for f in families.values()):
                    witness = y
            require(witness.bit_count() <= bound, detail, x, witness, bound)
            stats["obstructions"] += 1
            stats["tight"] += witness.bit_count() == bound
        stats["lists"] += 1

    if len(codes) <= 10:
        for x in range(1, full + 1):
            compare(x)
    else:
        compare(full)
        for k in (1, 2):
            for choice in combinations(range(len(codes)), k):
                compare(bits(choice))


def main():
    stats = Counter()
    for orders in [(1,), (2,), (3,), (4,), (2, 2), (5,), (6,), (7,), (8,), (2, 4),
                   (2, 2, 2), (9,), (3, 3), (10,), (11,), (12,), (2, 6)]:
        g = Abelian(orders)
        mu = mobius(g)
        for tile in range(1, g.top + 1, 2):
            if g.n % tile.bit_count() == 0:
                test(g, mu, tile, stats)
        g.shift.cache_clear()
    for orders, sides in [
            ((2, 2, 2, 2), (2, 2, 1, 1)), ((2, 2, 2, 2), (2, 2, 2, 1)),
            ((4, 2, 2, 2), (2, 2, 2, 1)), ((6, 2, 2), (3, 2, 1)),
            ((3, 3, 3), (3, 3, 1)), ((4, 4), (2, 2)), ((9, 25), (3, 5))]:
        g = Abelian(orders)
        test(g, mobius(g), g.encode(product(*(range(d) for d in sides))), stats)
        g.shift.cache_clear()
    require(all(stats[k] for k in ("tight", "obstructions", "multiplicity",
                                  "leading_subtractions")), stats)
    print(dict(sorted(stats.items())))


if __name__ == "__main__":
    main()
