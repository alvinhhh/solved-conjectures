"""Check path insertions, mixed obstructions and both cycle patterns."""
from itertools import combinations, combinations_with_replacement, permutations, product


def assign(choices, used=0, b_mask=0, need=0):
    if not choices:
        return (used & b_mask).bit_count() >= need
    left = choices[0] & ~used
    while left:
        bit = left & -left
        if assign(choices[1:], used | bit, b_mask, need):
            return True
        left -= bit
    return False


def path(rows, x_count):
    # X rows are initial in the input, but may appear anywhere on the path.
    for order in permutations(range(len(rows))):
        if order[0] >= x_count or order[-1] >= x_count or order[0] > order[-1]:
            continue
        if assign([rows[a] & rows[b] for a, b in zip(order, order[1:])]):
            return True
    return False


def cycle(rows):
    for tail in permutations(range(1, len(rows))):
        if len(tail) > 1 and tail[0] > tail[-1]:
            continue
        order = (0,) + tail + (0,)
        if assign([rows[a] & rows[b] for a, b in zip(order, order[1:])]):
            return True
    return False


def incidence():
    # d=3. A column permutation makes z an initial interval.
    weak = [m for m in range(64) if m.bit_count() >= 3]
    strong = [m for m in weak if m.bit_count() >= 4]
    starters = 0
    for rows in combinations_with_replacement(weak, 3):
        if any(a != b and a & b for a, b in combinations(rows, 2)):
            if not (path(rows, 3)):
                raise ValueError(rows)
            starters += 1
    print('d=3 heterogeneous starts', starters)
    paths = exceptions = 0
    for x_count, u_count in [(2, 0), (2, 1), (3, 0)]:
        for x in combinations_with_replacement(weak, x_count):
            for u in combinations_with_replacement(strong, u_count):
                old = x + u
                if not path(old, x_count):
                    continue
                for z in (15, 31, 63):
                    paths += 1
                    exception = (len(set(old)) == 1 and old[0].bit_count() == 3
                                 and (old[0] & z).bit_count() == 1)
                    if not (path(old + (z,), x_count) != exception):
                        raise ValueError((old, z))
                    exceptions += int(exception)
    # For the mixed cycle set F=7 by symmetry. Verify the exact exceptions.
    families = type_one = type_two = 0
    for u in combinations_with_replacement(strong, 3):
        families += 1
        if not (cycle(u)):
            raise ValueError('failed: cycle(u)')
        first = len(set(u)) == 1 and (u[0] & 7).bit_count() == 1
        second = u == (15, 23, 39)
        if not (cycle((7,) + u) != (first or second)):
            raise ValueError(u)
        type_one += int(first)
        type_two += int(second)
    print('d=3 path extensions', paths, 'exceptions', exceptions)
    print('d=3 mixed cycles', families, 'exception types', type_one, type_two)


def red_cycle(x, u, f, q):
    # Ground D has 6 points, F=f is D intersect A. A path on four rows
    # closed by v, or a cycle with v as a fourth row, can meet the quota.
    rows = x + u
    nx = len(x)
    beta = 63 ^ f
    for length in (3, 4):
        for order in permutations(range(len(rows)), length):
            if order[0] > order[-1]:
                continue
            if length == 4 and (order[0] >= nx or order[-1] >= nx):
                continue
            masks = [rows[i] for i in order]
            if length == 3:
                masks = [f] + masks + [f]
            links = [a & b for a, b in zip(masks, masks[1:])]
            need = q - sum(i >= nx for i in order)
            if assign(links, b_mask=beta, need=need):
                return True
    return False


def exceptions():
    # d=3, t=q=3. Canonical F=7, U in each classified obstruction.
    # Try one non-F row and one arbitrary row of X, with no other X rows.
    f = 7
    alternatives = [m for m in range(64) if m.bit_count() >= 3 and m != f]
    mixed = 0
    for u in [(57,)*3, (58,)*3, (60,)*3, (15, 23, 39)]:
        for x in combinations_with_replacement(alternatives + [f], 2):
            if x == (f, f):
                continue
            if not (red_cycle(x, u, f, 3)):
                raise ValueError((x, u))
            mixed += 1
    # d=3, t<3. Canonical repeated row H=7. Every strict row is its
    # complement plus a single point of H. Vary the actual partition of D.
    uniform = 0
    for t in (1, 2):
        for q in range(1, t+1):
            for f in range(64):
                if f.bit_count() != 3 + t - q or not (f & 56):
                    continue
                for u in combinations_with_replacement((57, 58, 60), t):
                    if not (red_cycle((7,)*4, u, f, q)):
                        raise ValueError((u, f, q))
                    uniform += 1
    print('d=3 direct red cycles in mixed / uniform exceptions', mixed, uniform)


def edges(seq):
    return list(zip(seq, seq[1:]))


def arc(i, j, n):
    return [(i + v) % n for v in range((j - i) % n + 1)]


def blue_gaps():
    checked = 0
    for d in range(3, 9):
        n = 2*d + 2
        # Rotate one U vertex to position zero.
        for chosen in combinations(range(1, n), d-1):
            u = set(chosen) | {0}
            x = set(range(n)) - u
            start = next(i for i in u if (i-1) % n in x and (i-2) % n in x)
            m = 1
            while (start+m) % n in u:
                m += 1
            kept = [(start+i) % n for i in range(-1 - (m % 2 == 0), m+1)]
            r = m//2 + 1
            b = d+1-r
            if not (len(kept) == 2*r+1 and 1 <= b <= d):
                raise ValueError('failed: len(kept) == 2*r+1 and 1 <= b <= d')
            more = sorted(x - set(kept))[:b-1]
            walk = kept[:]
            for j in range(b):
                walk.append(n+j)
                if j < b-1:
                    walk.append(more[j])
            if not (len(walk) == len(set(walk)) == n):
                raise ValueError('failed: len(walk) == len(set(walk)) == n')
            if not (sum(i in u or i >= n for i in walk) >= d+1):
                raise ValueError('failed: sum(i in u or i >= n for i in walk) >= d+1')
            for i,j in edges(walk + walk[:1]):
                if max(i,j) >= n:
                    if not (min(i,j) in x):
                        raise ValueError('failed: min(i,j) in x')
                else:
                    if not ((j-i) % n == 1):
                        raise ValueError('failed: (j-i) % n == 1')
            checked += 1
    print('blue gap patterns d=3..8', checked)


def rotate(p, a):
    i = p.index(a)
    return p[:i+1] + p[:i:-1]


def red_gaps():
    two = many = 0
    for q in range(3, 10):
        for sizes in product(range(3), repeat=q):
            n = q + sum(sizes)
            if n % 2 or n // 2 < q + 1:
                continue
            b, doubles = set(), []
            start = 0
            for size in sizes:
                b.add(start)
                if size == 2:
                    doubles.append((start, start+1, start+2, (start+3) % n))
                start += 1 + size
            if not (len(doubles) >= 2):
                raise ValueError('failed: len(doubles) >= 2')
            red = {frozenset((i, (i+1) % n)) for i in range(n)}
            for a, x, y, c in doubles:
                for w in b:
                    if w != c:
                        red.add(frozenset((a, (w-1) % n)))
                    if w != a:
                        red.add(frozenset((c, (w+1) % n)))
            if len(doubles) >= 3:
                i, k, j = doubles[:3]
                p = arc(i[3], i[0], n)
                p = rotate(rotate(p, j[2]), k[1])
                if not (p[0] in b and p[-1] == k[2] and p[-1] not in b):
                    raise ValueError('failed: p[0] in b and p[-1] == k[2] and p[-1] not in b')
                if not (set(p) == set(range(n)) - {i[1], i[2]}):
                    raise ValueError('failed: set(p) == set(range(n)) - {i[1], i[2]}')
                many += 1
            else:
                i, j = doubles
                if i[3] == j[0]:
                    i, j = j, i
                z, u = (i[3]+1) % n, (i[3]+2) % n
                p = (arc(u, j[0], n) + [i[2], i[3], z]
                     + arc(j[3], i[0], n) + [i[1]])
                if not (p[0] in b and p[-1] not in b):
                    raise ValueError('failed: p[0] in b and p[-1] not in b')
                if not (set(p) == set(range(n)) - {j[1], j[2]}):
                    raise ValueError('failed: set(p) == set(range(n)) - {j[1], j[2]}')
                two += 1
            if not (len(set(p)) == len(p) == n-2 and b.issubset(p)):
                raise ValueError('failed: len(set(p)) == len(p) == n-2 and b.issubset(p)')
            if not (all(frozenset(pair) in red for pair in edges(p))):
                raise ValueError('failed: all(frozenset(pair) in red for pair in edges(p))')
    print('red gap patterns q=3..9, two / more double gaps', two, many)


if __name__ == '__main__':
    incidence()
    exceptions()
    blue_gaps()
    red_gaps()
