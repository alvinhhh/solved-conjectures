"""The formula for all part sizes and an unrestricted minimax cross-check."""

from functools import cache


def game_chromatic_number(parts):
    """Take a nonempty iterable of positive integer part sizes."""
    sizes = tuple(parts)
    if not sizes or any(type(s) is not int or s < 1 for s in sizes):
        raise ValueError("expected positive integer part sizes")
    k = len(sizes)
    a, b, c = (sizes.count(v) for v in (1, 2, 3))
    if k == 1 or a == k:
        return k
    if k == 2:
        return 2 if a else 3
    potential = sum((s + 1) // 2 for s in sizes)
    if not a:
        cap = 2 * k - (2 if c else 1)
        return min(cap, potential) if b and sum(sizes) % 2 else cap

    big = sorted((s for s in sizes if s >= 3), reverse=True)
    n = len(big)
    odd = sum(s % 2 for s in big)
    if b:
        best = potential + (b - 1 if a % 2 == odd % 2 else 0)
        last = max(0, n - 1)
    elif c:
        best = potential - (a < odd) - (a <= odd + 1)
        if n == 1:
            return best
        last = max(0, n - c - 1)
    else:
        if n == 1:
            return min(2 * a - 1, potential)
        if n == 2 and a == big[0] == big[1] and a % 2:
            return 2 * a
        last = n - 2
        best = potential

    total = parity_count = 0
    for j in range(last + 1):
        if b and parity_count >= a:
            break
        q = (max(0, total + 1 - a) + 1) // 2
        best = min(best, 2 * k - 2 * j - 3 + q)
        if j < last:
            total += big[j]
            parity_count += big[j] % 2
    return best


@cache
def excess(parts, pool, alice):
    """Free minimax. Include pool moves and every distinct opening for both players."""
    if not parts:
        return 0
    options = []
    for i, s in enumerate(parts):
        if i == 0 or s != parts[i - 1]:
            rest = parts[:i] + parts[i+1:]
            options.append(excess(rest, pool + s - 1, not alice))
    if pool:
        options.append(int(not alice) + excess(parts, pool - 1, not alice))
    return (min if alice else max)(options)


def partitions(n, minimum=1):
    if not n:
        yield ()
    for r in range(minimum, n + 1):
        for tail in partitions(n - r, r):
            yield (r,) + tail


def check(parts):
    exact = len(parts) + excess(parts, 0, True)
    for order in (parts, parts[::-1]):
        predicted = game_chromatic_number(order)
        if exact != predicted:
            raise AssertionError((order, exact, predicted))


def main():
    count = mixed = 0
    for n in range(1, 26):
        for parts in partitions(n):
            check(parts)
            count += 1
            if 1 in parts and 2 in parts:
                mixed += 1
    for a in (5, 7, 9, 11, 13):
        parts = (1,) * a + (a, a)
        check(parts)
        if game_chromatic_number(parts) != 2 * a:
            raise AssertionError(("odd exception", a))
    for parts, expected in [((1, 2), 2), ((1, 2, 3, 3, 3), 7), ((1, 1, 2, 3, 3), 6)]:
        if game_chromatic_number(parts) != expected:
            raise AssertionError((parts, expected))
    for bad in ((), (2, 0), (3, -1), (1, 2.5), (True,)):
        try:
            game_chromatic_number(bad)
        except ValueError:
            continue
        raise AssertionError(("invalid input accepted", bad))
    print(f"PASS: {count} partitions through 25 vertices, {mixed} with singletons and pairs, "
          "5 odd exceptions, 3 boundary examples, 5 input guards")


if __name__ == "__main__":
    main()
