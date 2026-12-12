"""Exhaustive circular tests of the two maxima argument. Standard library only."""
from itertools import product
from collections import Counter


def partitions(length, q, prefix=(), used=0):
    # -1 = no boundary, otherwise a tiling index in order of first use.
    if len(prefix) == length:
        if used == q:
            yield prefix
        return
    if length - len(prefix) < q - used:
        return
    for color in range(-1, min(q, used + 1)):
        yield from partitions(length, q, prefix + (color,), max(used, color + 1))


def check(length, q):
    counts = Counter()
    outputs = []
    for letters in product('01', repeat=length):
        s = ''.join(letters)
        rotations = [s[i:] + s[:i] for i in range(length)]
        if max(rotations) == s:
            period = next(i for i in range(1, length + 1) if rotations[i % length] == s)
            outputs.append((s*2, rotations, period))
    for labels in partitions(length, q):
        cuts = [i for i, x in enumerate(labels) if x >= 0]
        intervals = []
        for c in range(q):
            positions = [i for i in cuts if labels[i] == c]
            intervals.extend(zip(positions, positions[1:] + [positions[0]+length]))
        M = max(j-i for i,j in intervals)
        for doubled, rays, p in outputs:
            counts['cases'] += 1
            if p > 2*M:
                counts['long_period'] += 1
            types = {doubled[i:j] for i,j in intervals}
            n = len(types)
            if n > q:
                if n == q+1 and p > 2*M:
                    counts['sharp_long_period'] += 1
                continue
            counts['saturated_or_more'] += 1
            # Finite version: n <= q forces a period at most 2M.
            assert p <= 2*M
            D = {t:max(rays[j%length] for i,j in intervals if doubled[i:j]==t) for t in types}
            cover = {}
            duplicate = False
            for i,j in intervals:
                for cut in (0,length):
                    if i <= cut <= j:
                        t = doubled[i:j]
                        assert D[t] == rays[j%length]
                        offset = cut-i
                        if t in cover:
                            gap = abs(offset-cover[t])
                            assert 0 < gap <= M and gap % p == 0
                            duplicate = True
                        cover[t] = offset
            if duplicate:
                counts['repeated_cover'] += 1
                continue
            assert set(cover)==types and n==q and 0 not in cuts
            b = max(cuts, key=lambda i:rays[i])
            B = rays[b]
            x, = [doubled[i:j] for i,j in intervals if j%length==b]
            y, = [doubled[i:j] for i,j in intervals if i==b]
            assert B == D[x] == (y+D[y])[:length]
            U = x[cover[x]:]+y[:cover[y]]
            assert 0 < len(U) <= 2*M and len(U)%p == 0
            assert rays[0] == (U + rays[0])[:length]
            counts['boundary_return'] += 1
    return counts


if __name__ == '__main__':
    total = Counter()
    for q in (2,3,4):
        subtotal = sum((check(m,q) for m in range(q,10 if q==2 else 9)),Counter())
        print('q =',q,dict(subtotal),flush=True)
        total.update(subtotal)
    print('PASS', dict(total))
