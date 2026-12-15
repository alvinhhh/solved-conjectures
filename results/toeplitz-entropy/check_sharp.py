"""Exact finite checks for the cyclic construction in SHARP.md."""
from functools import reduce
from operator import xor


def require(condition, reason):
    if not condition:
        raise ValueError(reason)


def field(s):
    """Find a binary modulus for which X cycles through all nonzero residues."""
    q = 1 << s
    for f in range(q + 1, 2*q, 2):
        x, powers = 1, []
        for _ in range(q - 1):
            powers.append(x)
            x <<= 1
            if x >= q:
                x ^= f
            if x == 1:
                break
        if len(powers) == q - 1 and x == 1:
            require(sorted(powers) == list(range(1, q)), "bad field")
            return powers, {v: i for i, v in enumerate(powers)}
    raise ValueError("no primitive polynomial")


def values(prefix, powers, logs):
    """All power sums on the prefix multiset, including the constant term."""
    n = len(powers)
    indices = [logs[v] for v in prefix if v]
    return [len(prefix) % 2] + [reduce(xor, (powers[a*i % n] for i in indices), 0)
                               for a in range(1, n)]


def weight(sums, a, remaining, q):
    """Return q times the score of the residual polynomial."""
    if not remaining:
        return q * bool(sums[a])
    best = 0
    c = a
    while True:
        if sums[c] and bin(a-c).count("1") >= remaining:
            best = q-a+c  # descending submasks, last success gives largest degree
        if c == 0:
            return best
        c = (c-1) & a


def choose(s, powers, logs):
    q, n = 1 << s, len(powers)
    pairs = [(m, min((a << i) % n for i in range(s)))
             for m in range(1, s//2+1) for a in range(1, n) if bin(a).count("1") >= m]
    start = score = sum(q-a for _, a in pairs)
    prefix, basis, fixed = [0], [], 0
    for b in range(1, s//2+1):
        trials = []
        for v in range(q):
            table = values(prefix + [v ^ x for x in prefix], powers, logs)
            trials.append(fixed + sum(weight(table, a, m-b, q) for m, a in pairs if m >= b))
        require(sum(trials) >= q*score, "conditional average")
        score = max(trials)
        v = trials.index(score)
        basis.append(v)
        prefix += [v ^ x for x in prefix]
        table = values(prefix, powers, logs)
        fixed += q * sum(bool(table[a]) for m, a in pairs if m == b)
    require(score == fixed >= start, "final score")
    # Repair from the first dependence, if any.
    span = [0]
    for i, v in enumerate(basis):
        if v in span:
            basis[i] = v = next(u for u in range(q) if u not in span)
        span += [v ^ x for x in span]
    return basis, fixed // q


def pivots(mask, n):
    """Eliminate all cyclic shifts, processing columns from left to right."""
    rows, positions = {}, []
    for j in range(n):
        x = mask
        while x:
            i = x.bit_length() - 1
            if i not in rows:
                rows[i] = x
                positions.append(j)
                break
            x ^= rows[i]
        mask = ((mask << 1) & ((1 << n)-1)) | (mask >> (n-1))
    return positions


def layers(s, basis, powers, logs):
    q, n = 1 << s, len(powers)
    traces = [reduce(xor, (powers[(a << i) % n] for i in range(s))) for a in range(n)]
    require(set(traces) == {0, 1}, "trace image")
    g = [(-1)**t for t in traces]
    require(sum(g) == -1, "character sum")
    for k in range(n):
        require(sum(g[i]*g[i-k] for i in range(n)) == q*int(k == 0)-1, "Gram")
    blocks, span = [], [0]
    for m, v in enumerate(basis, 1):
        require(v not in span, "dependent prefix")
        span += [v ^ x for x in span]
        indices = [logs[x] for x in span if x]
        p = [int(all(traces[(i+j) % n] == 0 for j in indices)) for i in range(n)]
        d = [-1]*n
        for j in indices:
            d[-j % n] += 1
        require(sum(d) == 2**m - q and sum(d) % 2 == 0, "constant projection")
        for i in range(n):
            require(sum(g[i-j]*d[j] for j in range(n)) == 2**m * p[i], "representation")
            require(2**m * sum((g[j-i]-1)*p[j] for j in range(n)) == q*d[i], "decoder")
        sums = values(span, powers, logs)
        points = [a for a in range(1, n) if sums[a]]
        require(all(bin(a).count("1") >= m for a in points), "ineligible exponent")
        for a in range(1, n):
            projection = reduce(xor, (powers[-a*i % n] for i in range(n) if d[i] % 2), 0)
            require(projection == sums[a], "character multiplier")
        mask = sum((x % 2) << i for i, x in enumerate(d))
        rank = len(points)
        require(pivots(mask, n) == list(range(rank)), "first shifts")
        blocks.append((rank, p))
    return blocks


def packed(h, s, blocks):
    """Check every retained column in the first H rows and all tape bounds."""
    n = (1 << s)-1
    t, width = h // n, (h**h).bit_length()-1
    require((h // (h-1).bit_length()).bit_length()-1 == s, "height")
    height = t*n
    tape = {}
    for layer, (_, p) in enumerate(blocks):
        for delta in range(1-height, height):
            d = delta - 2*layer*height
            require(1-width <= d < h and d not in tape, "diagonal overlap or overflow")
            tape[d] = 0 if delta % t else p[(delta//t) % n]
    count = 0
    for layer, (rank, p) in enumerate(blocks):
        for j in range(rank):
            for b in range(t):
                c = 2*height*layer + b + t*j
                require(c < width, "column bound")
                for i in range(height):
                    want = p[(i//t - j) % n] if i % t == b else 0
                    require(tape[i-c] == want, "copy mismatch")
                count += 1
    return count


def subsets(blocks):
    # Base 32 packs coordinates without carry for at most sixteen columns.
    sums = {0}
    for rank, p in blocks:
        for j in range(min(rank, 16//len(blocks))):
            col = sum(p[i-j] << (5*i) for i in range(len(p)))
            more = {x + col for x in sums}
            require(sums.isdisjoint(more), "colliding subset sums")
            sums.update(more)
    return len(sums)


def main():
    for s in range(4, 8):
        powers, logs = field(s)
        basis, score = choose(s, powers, logs)
        blocks = layers(s, basis, powers, logs)
        require(sum(r for r, _ in blocks) >= score, "lost after repair")
        h = (s + (s-1).bit_length() + 1) * (1 << s) + 3
        print("s", s, "ranks", [r for r, _ in blocks], "h", h,
              "selected", packed(h, s, blocks), "subset sums", subsets(blocks))
    powers, logs = field(10)
    require(not any(values([0, 1, 1, 0], powers, logs)), "dependent tuple control")
    sums = values([0, 1, 2, 3], powers, logs)
    missing = [a for a in range(1, len(powers)) if bin(a).count("1") >= 2 and not sums[a]]
    require(missing, "eligibility alone need not imply nonvanishing")
    print("degree 10, first two power basis elements, first missing eligible exponent", missing[0])


if __name__ == "__main__":
    main()
