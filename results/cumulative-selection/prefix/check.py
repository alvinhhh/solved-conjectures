"""Verify the instance and loss bounds using integer arithmetic only."""
from pathlib import Path

N, D = 1664069019, 10**9
OLD = 1663991889


def require(ok, what):
    if not ok:
        raise ValueError(what)


def H(z):
    return z * (z + 1) // 2 if z > 0 else 0


def score(k, counts, segments):
    """Actual score via the rectangular row segments, independent of the loss formula."""
    result = left = 0
    for right, pieces in zip(counts, segments):
        if left >= k:
            break
        for start, end, val in pieces:
            if start >= k:
                break
            stop = min(k, end)
            result += val * (H(stop - left) - H(start - left)
                             - H(stop - right) + H(start - right))
        left = right
    return result


def verify():
    lines = Path(__file__).with_name('instance.tsv').read_text().splitlines()
    require(lines[0].split() == ['w', 'q', 'c', 'v'], 'header')
    data = [tuple(map(int, line.split())) for line in lines[1:]]
    require(len(data) == 60 and all(len(t) == 4 for t in data), 'shape')
    w, q, c, v = zip(*data)
    b = len(w)
    require(N > OLD > D > 0 and w[0] == q[0] == 1 and c[0] == 0, 'first type')
    require(c[-1] == w[-1] and q[-1] == w[-1] + 1 and v[-1] > 0, 'last type')
    require(v[0] * D == v[1] * N, 'first ratio')
    d = [v[i] - v[i + 1] for i in range(b - 1)]
    a = [(w[i+1] - c[i]) * v[i+1] - (w[i] - c[i]) * v[i] for i in range(b-1)]
    overlaps = set()
    for i in range(b - 1):
        require(w[i] < w[i+1] and q[i] < q[i+1] and c[i] < c[i+1], ('order', i+1))
        require(0 <= q[i]-1 <= c[i] < w[i] and d[i] > 0 and a[i] >= 0, ('row', i+1))
        if i+2 < b:
            require(c[i+2] >= w[i], ('second successor', i+1))
            if c[i+1] < w[i]:
                overlaps.add(i)
                require(d[i]*(w[i]-c[i]) >= 2*d[i+1]*(w[i]-c[i+1]), ('slope', i+1))
                require(2*a[i+1] >= a[i], ('cost', i+1))
    # Multiply an indicator segment at a time to get actual scores independently.
    segments = []
    for i in range(b):
        starts = (0,) + c[:i]
        ends = c[:i] + (w[i],)
        segments.append(list(zip(starts, ends, v[:i+1])))
    L, chosen, gaps, benchmarks = [0], [()], [], []
    for j in range(b):
        bench = H(w[j])*v[j] + sum(H(c[i])*d[i] for i in range(j))
        benchmarks.append(bench)
        loss = L[j]
        if j < b-1:
            loss += d[j]*(H(w[j]-q[j]+1) - H(c[j]-q[j]+1))
            if j in overlaps:
                loss += d[j+1]*(H(w[j]-q[j+1]) - H(c[j+1]-q[j+1]))
            options = [(L[j] + q[j]*a[j], chosen[j])]
            if j-1 in overlaps:
                cost = L[j-1] + (q[j-1]-1)*a[j-1] + (q[j]+1)*a[j]
                options.append((cost, chosen[j-1] + (j-1,)))
            z, pairs = min(options)
            L.append(z)
            chosen.append(pairs)
        gap = N*loss - (N-D)*bench
        require(gap >= 0, ('negative margin', j+1, gap))
        gaps.append(gap)
        x = list(q[:-1]) + [w[-1]]
        for i in chosen[j]:
            x[i] -= 1
            x[i+1] += 1
        if j < b-1:
            x[j] -= 1
        require(all(0 <= x[i] <= w[i] for i in range(b)) and x == sorted(x), ('word', j+1))
        require(D*bench-N*score(w[j], x, segments) == gap, ('direct margin', j+1))
    require(chosen[:6] == [()]*6 and chosen[6] == (4,) and chosen[7:9] == [(5,)]*2
            and all(z == (5, 7) for z in chosen[9:]), 'minimum partition changes')
    require([i+1 for i in sorted(overlaps) if a[i] > a[i+1]] == [5, 6, 8],
            'pair savings')
    # Upper certificate for one word. Check each closed quadratic piece.
    p = [(z+2)//4 for z in w[:-1]] + [w[-1]]
    require(p[0] == 0 and p[1] >= 1 and p == sorted(p)
            and all(x <= y for x, y in zip(p, w)), 'attaining word')
    tests = set()
    for j, right in enumerate(w):
        left = w[j-1] if j else 0
        base = benchmarks[j-1] if j else 0
        cache = {}
        def slack(k):
            if k not in cache:
                cache[k] = N*score(k, p, segments) - D*(base + v[j]*(H(k)-H(left)))
            return cache[k]
        cuts = {left, right}
        cuts.update(x for i in range(j, b-1) if left < (x := max(c[i], p[i])) < right)
        points = sorted(cuts)
        for l, r in zip(points, points[1:]):
            candidates = {l, r}
            if r-l >= 2:
                slope = slack(l+1)-slack(l)
                curve = slack(l+2)-slack(l+1)-slope
                if curve > 0:
                    candidates.add(max(l, min(r, l-slope//curve)))
            for k in candidates:
                require(slack(k) >= 0, ('upper word', j+1, k))
                tests.add((j, k))
    require(gaps[0] == 0 and min(gaps[1:]) > 0, 'margin summary')
    print('Types, items, last deadline:', b, sum(w), w[-1])
    print('Overlaps:', len(overlaps), 'final pair starts:', [i+1 for i in chosen[-1]])
    print('Zero first margin. Least remaining margin:', min(gaps[1:]))
    print('Direct margins:', len(gaps), 'upper tests:', len(tests))
    print('Exact ratio:', N, '/', D, 'gain:', N-OLD, '/', D)


if __name__ == '__main__':
    verify()
