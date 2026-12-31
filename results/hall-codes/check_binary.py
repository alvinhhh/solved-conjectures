"""Check the sharp binary examples with the common-period algorithm."""

from itertools import product


def require(ok, *state):
    if not ok:
        raise ValueError(state)


def span(generators):
    points = {0}
    for v in generators:
        if v not in points:
            points |= {x ^ v for x in points}
    return points


def periods(points):
    require(0 in points)
    return {h for h in points if all(x ^ h in points for x in points)}


def projection(points, kernel):
    # Take the smallest bit mask of each coset as its representative.
    # This linear map is reduction by a row-echelon basis.
    return {min(x ^ h for h in kernel) for x in points}


def closure(tile, codes, order):
    kernel = {0}
    while len(kernel) < order:
        old_size = len(kernel)
        tile_periods = periods(projection(tile, kernel))
        kernel = span(kernel | tile_periods)
        common = set.intersection(*(projection(c, kernel) for c in codes))
        # Every code is linear, so it is its own period space.
        kernel = span(kernel | common)
        if len(kernel) == old_size:
            break
    return kernel


def check(n):
    k = (n - 1) // 2
    order = 1 << n
    extra = 0 if n % 2 else order // 2
    tile = {t | (x << 1) | ((t * x) << (k + 1)) | e
            for t, x, e in product((0, 1), range(1 << k), {0, extra})}
    require(0 in tile and len(span(tile)) == order, n)
    require(periods(tile) == {0, extra}, n)
    axes = [1 << (j + 1) for j in range(k)]
    outputs = [a << k for a in axes]
    codes = []
    for i in range(k):
        basis = set(outputs) - {outputs[i]}
        basis.add(axes[(i + 1) % k] ^ outputs[i])
        code = span(basis)
        require(len(tile) * len(code) == order, n, i)
        require(len({x ^ y for x in tile for y in code}) == order, n, i)
        codes.append(code)
    require(closure(tile, codes, order) == {0, extra}, n)
    for i in range(k):
        require(len(closure(tile, codes[:i] + codes[i+1:], order)) == order,
                n, i)
    print("dimension", n, "members", k, "one-member deletions verified", k)


if __name__ == "__main__":
    for dimension in range(5, 13):
        check(dimension)
