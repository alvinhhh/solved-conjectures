"""Check the opening rule directly against all legal moves, using exact integers."""

from functools import cache


def partitions(n, least=1):
    if not n:
        yield ()
        return
    for s in range(least, n + 1):
        for tail in partitions(n - s, s):
            yield (s,) + tail


def openings(parts):
    for i, r in enumerate(parts):
        if i == 0 or r != parts[i - 1]:
            yield r, parts[:i] + parts[i + 1:]


@cache
def value(parts, p, bob, fixed):
    """Only the fixed variant restricts Bob, even if the pool is nonempty."""
    if not parts:
        return 0
    if bob and fixed:
        if p:
            return 1 + value(parts, p - 1, False, True)
        if parts[-1] >= 3:
            return value(parts[:-1], parts[-1] - 1, False, True)
        return value(parts[1:], parts[0] - 1, False, True)
    choices = [value(rest, p + r - 1, not bob, fixed) for r, rest in openings(parts)]
    if p:
        choices.append(int(bob) + value(parts, p - 1, not bob, fixed))
    return (max if bob else min)(choices)


def check(test, *witness):
    if not test:
        raise AssertionError(witness)


def verify(limit=24):
    positions = exchanges = small = even = 0
    for weight in range(1, limit + 1):
        for u in partitions(weight):
            for p in range(limit + 1 - weight):
                alice = value(u, p, False, False)
                bob = value(u, p, True, False)
                check(alice == value(u, p, False, True), "Alice", u, p)
                check(bob == value(u, p, True, True), "Bob", u, p)
                positions += 1
                if p:
                    check(bob == 1 + value(u, p - 1, False, False), "pool", u, p)
                if u[-1] <= 2:
                    x, y = u.count(1), u.count(2)
                    extra = max(0, y - 1)
                    goal = min(x + y - 1, p // 2 + ((x + p) % 2 == 0) * extra)
                    check(alice == goal, "small Alice", u, p)
                    if p == 0:
                        check(bob == (x % 2) * extra, "small Bob", u, p)
                    small += 1
                if u[-1] >= 4 and u[-1] % 2 == 0:
                    check(alice <= value(u[:-1], p, False, False) + (u[-1] - 2) // 2,
                          "extra even part", u, p)
                    even += 1
            if u[-1] >= 3:
                chosen = value(u[:-1], u[-1] - 1, False, False)
                for b, rest in openings(u):
                    if b < u[-1]:
                        check(chosen >= value(rest, b - 1, False, False), "exchange", u, b)
                        exchanges += 1
    # Negative control. With only ones and twos, the largest can be strictly worse.
    check(value((1, 2, 2), 0, True, False) == 1, "open the singleton")
    check(value((1, 2), 1, False, False) == 0, "opening a pair loses a point")
    print(f"PASS: {positions} positions for both movers, {exchanges} exchanges, "
          f"{small} small-part states, {even} even-part bounds and one negative control")


if __name__ == "__main__":
    verify()
