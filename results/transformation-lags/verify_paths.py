"""Check directional padding and the examples in SHARP.md using integer maps."""
from collections import defaultdict
from itertools import product


def require(test, *context):
    if not test:
        raise AssertionError(context)


def compose(f, g):
    return tuple(g[x] for x in f)


def powers(f, length):
    out = [tuple(range(len(f)))]
    for _ in range(length):
        out.append(compose(out[-1], f))
    return out


def sizes(aa, bb, g, h, m):
    return [len(set(zip(aa[i], g)) | set(zip(h, bb[m-i]))) for i in range(m+1)]


def all_witnesses(pointed):
    # The two universes here are T_3 and the representation of P_2 with a sink.
    maps = [f for f in product(range(3), repeat=3) if not pointed or f[0] == 0]
    pp = {f: powers(f, 9) for f in maps}
    choices = defaultdict(list)
    for g, h in product(maps, repeat=2):
        choices[compose(g, h), compose(h, g)].append((g, h))
    for m in range(1, 6):
        count = 0
        for a, b in product(maps, repeat=2):
            aa, bb = pp[a], pp[b]
            for g, h in choices[aa[m], bb[m]]:
                if compose(a, g) != compose(g, b) or compose(b, h) != compose(h, a):
                    continue
                count += 1
                for r in range(m):
                    s = m-1-r
                    left = sizes(aa, bb, compose(g, bb[r]), h, m+r)
                    right = sizes(aa, bb, g, compose(h, aa[s]), m+s)
                    require(min(max(left), max(right)) <= 3, a, b, g, h, m, r)
        print("P2" if pointed else "T3", "lag", m, "witnesses", count,
              "padding tests", m*count)


def trees(m):
    u, v = m//2, m-m//2
    c = m+u
    q = m if m % 2 else m+2
    black = q*u+1 if m % 2 else q*q//2
    white = q*q-black
    lengths = [4*m*(p+1) for p in range(q*q)]
    n = 1+c+q*u+sum(lengths)+black*v
    require(n == 1+c+q*v+sum(lengths)+white*u, "balance")
    # Row-major order deliberately makes some stems monochromatic.
    paths = []
    for side, stem in enumerate((u, v)):
        next_id = 1+c+q*stem
        line = []
        for p, length in enumerate(lengths):
            label = p % q if side else p//q
            start = 1+c+label*stem
            end = next_id+length+(u if side and p >= black else
                                  v if not side and p < black else 0)
            line.append([*range(c+1), *range(start, start+stem), *range(next_id, end)])
            next_id = end
        require(next_id == n, "size")
        paths.append(line)

    def shift(source, target, offset):
        out = [-1]*n
        for src, dst in zip(paths[source], paths[target]):
            for depth, x in enumerate(src):
                y = dst[max(0, depth-offset)]
                require(out[x] in (-1, y), "ambiguous", source, x)
                out[x] = y
        require(min(out) == 0 and out[0] == 0, "total pointed map")
        return tuple(out)

    a, b = shift(0, 0, 1), shift(1, 1, 1)
    aa, bb = powers(a, c), powers(b, c)
    g0, h0 = shift(0, 1, u), shift(1, 0, v)
    first = None
    tests = 0
    for extra in range(u+1):
        for r in range(extra+1):
            s = extra-r
            g, h = compose(g0, bb[r]), compose(h0, aa[s])
            l = m+extra
            require(compose(a, g) == compose(g, b) and compose(b, h) == compose(h, a),
                    "intertwining")
            require(compose(g, h) == aa[l] and compose(h, g) == bb[l], "lag")
            z = sizes(aa, bb, g, h, l)
            require(z[u+r]-n == white*u-q*u-black*r-white*s, "peak", m, r, s)
            if extra < u:
                require(z[u+r] > n, "early fit", m, r, s)
            if max(z) <= n and first is None:
                first = l
            tests += 1
    require(first == c, "sharp", m)
    print("trees", "lag", m, "vertices", n, "paddings", tests, "first fit", first)


if __name__ == "__main__":
    for pointed in (False, True):
        all_witnesses(pointed)
    for m in range(2, 7):
        trees(m)
