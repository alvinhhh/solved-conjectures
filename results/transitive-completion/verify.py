"""Exact small-order certificates and finite checks of the completion argument."""

from collections import Counter
from itertools import combinations, permutations, product
from math import comb


def require(condition, reason):
    if not condition:
        raise ArithmeticError(reason)


def cyclic(n, mask):
    """First bit selects the sign of 1. The element of order 2 is omitted."""
    d = (n - 1) // 2
    require(0 <= mask < 2**d, "invalid mask")
    steps = {(i if (mask >> (i-1)) & 1 else -i) % n for i in range(1, d + 1)}
    require(len(steps) == d and not steps.intersection(-s % n for s in steps),
            "opposite cyclic differences")
    return [[int((y-x) % n in steps) for y in range(n)] for x in range(n)]


def lower_checks():
    for n, scores, expected in ((10, [1, 1, 1], 4), (13, [0, 2, 2, 2], 120),
                                (14, [0, 2, 2, 2], 48)):
        tested = 0
        masks = 2**((n-1)//2)
        for mask in range(masks):
            h = cyclic(n, mask)
            for sink in range(1, n):
                if not h[0][sink]:
                    continue
                common = [u for u in range(n) if h[0][u] and h[u][sink]]
                for w in combinations(common, len(scores)):
                    if not all(h[x][y] or h[y][x] for x, y in combinations(w, 2)):
                        continue
                    tested += 1
                    actual = sorted(sum(h[x][y] for y in w) for x in w)
                    require(actual != scores, (n, mask, sink, w))
        require(tested == expected, (n, tested))
        print(f"Lower order {n}: {masks} masks, {tested} middle tournaments, 0 hits")


def upper_checks():
    for k, n, masks in ((1, 1, [0]), (2, 3, [0]), (3, 5, [0]), (4, 7, [0, 3]),
                        (5, 11, [0, 1]), (6, 15, [0, 1, 2])):
        seen = set()
        pairs = tuple(combinations(range(k), 2))
        for mask in masks:
            h = cyclic(n, mask)
            require(all(h[x][y] + h[y][x] == 1 for x, y in combinations(range(n), 2)),
                    "host is not a tournament")
            for tail in permutations(range(1, n), k-1):
                labels = (0,) + tail
                word = 0
                for a, b in pairs:
                    word = (word << 1) | h[labels[a]][labels[b]]
                seen.add(word)
        require(len(seen) == 2**comb(k, 2), (k, n, len(seen)))
        print(f"Upper k={k}, order {n}: {len(seen)} labelled tournaments")


def singer(p):
    """Search cubic fields for a generator modulo nonzero prime-field scalars."""
    n = p*p + p + 1
    for a, b, c in product(range(p), repeat=3):
        # Modulus X^3 + c X^2 + b X + a. No root implies irreducibility.
        if any((x**3+c*x*x+b*x+a) % p == 0 for x in range(p)):
            continue
        u, v, w = 1, 0, 0
        line = []
        for step in range(n):
            if w == 0:
                line.append(step)
            u, v, w = -w*a % p, (u-w*b) % p, (v-w*c) % p
            if v == w == 0:
                break
        if step == n-1 and v == w == 0 and u:
            require(len(line) == p+1, "projective line")
            freq = Counter((x-y) % n for x, y in permutations(line, 2))
            require(freq == Counter(range(1, n)), "difference frequencies")
            return n, line
    raise ArithmeticError(("no generator", p))


def difference_checks():
    checked = 0
    for p in (2, 3, 5, 7, 11, 13, 17, 19, 23, 29, 31):
        n, line = singer(p)
        for x, y in permutations(line, 2):
            require((x-y) % n != (y-x) % n, "involution on line")
            checked += 1
        if p > 3:
            continue
        # All ternary patterns give distinct words, even after adding a point.
        for image in (line, line + [next(t for t in range(n) if t not in line)]):
            words = set()
            for labels in product((-1, 0, 1), repeat=n//2):
                table = [0] + list(labels) + [-x for x in reversed(labels)]
                words.add(tuple(table[(y-x) % n] for x, y in combinations(image, 2)))
            require(len(words) == 3**(n//2), (p, image))
    print(f"Singer checks: 11 prime orders, {checked} ordered differences")


def orbit_checks():
    """Test transpose orbits, counts and the stabilizer bound on explicit actions."""
    total = 0
    for n in range(3, 10):
        actions = [(1,), (1, -1)]
        if n == 7:
            actions.append((1, 2, 4))
        for multipliers in actions:
            # Translation group, dihedral group, and the order 21 action on 7.
            action = [tuple((a*i+b) % n for i in range(n))
                      for a in multipliers for b in range(n)]
            pair_color = {(x, y): min((g[x], g[y]) for g in action)
                          for x, y in permutations(range(n), 2)}
            colors = set(pair_color.values())
            require(len(colors) <= n-1, "row bound")
            if len(action) > n:
                require(4 * (len(colors)+1) <= 3*n, "nonregular rank")
            rev = {c: pair_color[c[1], c[0]] for c in colors}
            require(all(rev[rev[c]] == c for c in colors), "involution")
            reps = sorted(c for c in colors if c < rev[c])
            for image in combinations(range(n), min(4, n)):
                ordered = [pair_color[p] for p in combinations(image, 2)]
                words = set()
                for states in product((-1, 0, 1), repeat=len(reps)):
                    label = dict.fromkeys(colors, 0)
                    for rep, s in zip(reps, states):
                        label[rep], label[rev[rep]] = s, -s
                    words.add(tuple(label[c] for c in ordered))
                tour = sum(0 not in word for word in words)
                pairs = len({min(c, rev[c]) for c in ordered if c != rev[c]})
                require(len(words) == 3**pairs, "ternary image count")
                require(tour == (0 if any(c == rev[c] for c in ordered) else 2**pairs),
                        "tournament image count")
                require(tour**2 <= 2**len(colors) and len(words)**2 <= 3**len(colors),
                        "squared count")
                total += 1
    print(f"Orbital checks: {total} image sets")


if __name__ == "__main__":
    lower_checks()
    upper_checks()
    difference_checks()
    orbit_checks()
